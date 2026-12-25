import AdS4CFT3.StressPosition
import AdS4CFT3.GravitonBY
import AdS4CFT3.Gravity

/-! # Einstein stress-tensor dictionary in AdS₄/CFT₃

The source h₁₁=1, h₂₂=−1 multiplies Tᵢⱼ/2 in the standard variation of the
boundary metric. The output polarization is (T₁₁−T₂₂)/2. We match the bulk
answer to a smooth representative of a tempered Fourier distribution, not
by attempting to evaluate a distribution directly on a single momentum. -/
noncomputable section
namespace AdS4CFT3.CFT.Stress
open Spin Riesz Current Real Set Filter MeasureTheory TemperedDistribution FourierTransform
open LineDeriv
open scoped SchwartzMap FourierTransform Topology

def cycle (q : ℝ) : E3 := EuclideanSpace.single (2:Fin 3) (q/(2*π))

/-- Half-contraction Eᵢⱼ Cᵢⱼₖₗ Eₖₗ for E=diag(1,−1,0). This half is the
output polarization; the distinct 1/2 due to the metric coupling comes later. -/
def channel (q : ℝ) : ℝ :=
  (symbol (cycle q) 0 0 0 0-symbol (cycle q) 0 0 1 1-
   symbol (cycle q) 1 1 0 0+symbol (cycle q) 1 1 1 1)/2

theorem channel_angular {q : ℝ} (hq : 0<q) : channel q = π^2*q^3/24 := by
  have hn : ‖cycle q‖ = q/(2*π) := by
    simp [cycle,EuclideanSpace.single,Real.norm_eq_abs,hq.le]
  have h0 : cycle q 0=0 := by simp [cycle,EuclideanSpace.single]
  have h1 : cycle q 1=0 := by simp [cycle,EuclideanSpace.single]
  norm_num [channel,symbol,p,hn,h0,h1,δ]
  field_simp [Real.pi_pos.ne',hq.ne']; ring

/-- Dimensionless C_T convention fixed by the separated tensor. -/
def central (L G : ℝ) : ℝ := 3*L^2/(π^3*G)

/-- For any nonzero angular momentum, matching the two linear responses fixes
the coefficient uniquely, rather than inserting its value as a convention. -/
theorem normalisation_iff (L : ℝ) {G q : ℝ} (hG : 0<G) (hq : 0<q) (C : ℝ) :
    L^2/(16*π*G)*q^3 = (C/2)*channel q ↔ C=central L G := by
  rw [channel_angular hq,show C/2*(π^2*q^3/24)=C*(π^2*q^3/48) by ring]
  have hn : π^2*q^3/48 ≠ 0 := by positivity
  constructor
  · intro h
    rw [(eq_div_iff hn).mpr h.symm,central]
    field_simp [hG.ne',Real.pi_pos.ne',hq.ne']; ring
  · rintro rfl
    unfold central
    field_simp [hG.ne',Real.pi_pos.ne']; ring

/-- Actual finite-cutoff Brown–York response tends to the CFT Fourier
observable times its standard metric-source factor. Classical Dirichlet
Einstein gravity, flat boundary, one regular TT polarization, positive q. -/
theorem boundary_stress_dict {L G q : ℝ} (hL : 0<L) (hG : 0<G) (hq : 0<q) (r : ℝ) :
    Tendsto (fun z : ℝ => deriv (fun e => Graviton.BY.polarization L G z
      (Graviton.eval (Graviton.perturbed (Graviton.waveField q) e) z r)) 0) (𝓝[>] 0)
      (𝓝 ((central L G/2)*channel q*Real.cos (q*r))) := by
  rw [← (normalisation_iff L hG hq _).mpr rfl]
  exact Graviton.BY.boundary_stress hL q r

/-- Uniqueness from the limit of the computed Brown–York stress at an antinode. -/
theorem central_unique {L G q C : ℝ} (hL : 0<L) (hG : 0<G) (hq : 0<q)
    (hmatch : Tendsto (fun z : ℝ => deriv (fun e => Graviton.BY.polarization L G z
      (Graviton.eval (Graviton.perturbed (Graviton.waveField q) e) z 0)) 0) (𝓝[>] 0) (𝓝 ((C/2)*channel q))) :
    C=3*L^2/(π^3*G) := by
  apply (normalisation_iff L hG hq C).mp
  simpa using tendsto_nhds_unique (Graviton.BY.boundary_stress hL q 0) hmatch

/-- One theorem records both genuine restrictions of the CFT distribution
and the matched response. No microscopic field theory, finite-N statement
or nonperturbative duality is assumed or concluded. -/
theorem einstein_stress_dictionary {L G q : ℝ} (hL : 0<L) (hG : 0<G) (hq : 0<q) (r : ℝ) :
    (∀ (i j k l:Fin 3) (f : 𝓢(E3,ℂ)), HasCompactSupport (f:E3→ℂ) → (0:E3)∉tsupport (f:E3→ℂ) →
      stress i j k l f = ∫ x:E3, tensorTwo 3 x.ofLp i j k l • f x) ∧
    (∀ (i j k l:Fin 3) (f : 𝓢(E3,ℂ)), 𝓕 (stress i j k l) f = ∫ ξ:E3, symbol ξ i j k l • f ξ) ∧
    Tendsto (fun z : ℝ => deriv (fun e => Graviton.BY.polarization L G z
      (Graviton.eval (Graviton.perturbed (Graviton.waveField q) e) z r)) 0) (𝓝[>] 0)
      (𝓝 ((3*L^2/(π^3*G)/2)*channel q*Real.cos (q*r))) :=
  ⟨stress_restricted,stress_fourier,boundary_stress_dict hL hG hq r⟩

/-- Transverse projector on nonzero momentum. -/
def P (ξ : E3) (i j : Fin 3) := δ i j-ξ i*ξ j/‖ξ‖^2
def TT (ξ : E3) (i j k l : Fin 3) :=
  (P ξ i k*P ξ j l+P ξ i l*P ξ j k-P ξ i j*P ξ k l)/2

theorem symbol_TT {ξ : E3} (hξ : ξ≠0) (i j k l : Fin 3) :
    symbol ξ i j k l = π^2/24*(2*π*‖ξ‖)^3*TT ξ i j k l := by
  simp only [symbol,p,TT,P]
  field_simp [(norm_pos_iff.mpr hξ).ne']
  ring

def numerator (ξ : E3) (i j k l : Fin 3) :=
  p ξ i k*p ξ j l+p ξ i l*p ξ j k-p ξ i j*p ξ k l

lemma p_symmetric (ξ : E3) (i j : Fin 3) : p ξ i j=p ξ j i := by
  unfold p; rw [delta_symm i j]; ring

lemma p_radial (ξ : E3) (j : Fin 3) : (∑ i, ξ i*p ξ i j)=0 := by
  have he (i : Fin 3) : ξ i*p ξ i j=(ξ i*δ i j)*‖ξ‖^2-ξ i^2*ξ j := by unfold p; ring
  simp_rw [he,Finset.sum_sub_distrib,←Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq]
  simp [δ,mul_comm]

lemma p_trace (ξ : E3) : (∑ i, p ξ i i)=2*‖ξ‖^2 := by
  have he (i : Fin 3) : p ξ i i=‖ξ‖^2-ξ i^2 := by simp [p,δ,pow_two]
  simp_rw [he,Finset.sum_sub_distrib,← EuclideanSpace.real_norm_sq_eq]
  simp; ring

lemma p_square (ξ : E3) (k l : Fin 3) :
    (∑ i, p ξ i k*p ξ i l) = ‖ξ‖^2*p ξ k l := by
  have he (i : Fin 3) : p ξ i k*p ξ i l=(δ i k*p ξ i l)*‖ξ‖^2-(ξ i*p ξ i l)*ξ k := by
    unfold p; ring
  simp_rw [he,Finset.sum_sub_distrib,←Finset.sum_mul,p_radial]
  simp [δ,ite_mul,mul_comm]

lemma numerator_trace (ξ : E3) (k l : Fin 3) : (∑ i, numerator ξ i i k l)=0 := by
  simp only [numerator,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,p_square,p_trace]
  rw [p_symmetric ξ l k]; ring

lemma numerator_radial (ξ : E3) (j k l : Fin 3) : (∑ i, numerator ξ i j k l*ξ i)=0 := by
  have he (i : Fin 3) : numerator ξ i j k l*ξ i =
    (ξ i*p ξ i k)*p ξ j l+(ξ i*p ξ i l)*p ξ j k-(ξ i*p ξ i j)*p ξ k l := by unfold numerator; ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,p_radial]
  simp

lemma poly4_real (ξ : E3) (i j k l : Fin 3) : poly4 i j k l ξ = (numerator ξ i j k l:ℂ) := by
  simp [poly4,poly_real,numerator]; ring

lemma sum_mult_zero {u : Fin 3→E3→ℂ} (hu : ∀ i, (u i).HasTemperateGrowth) (hz : ∀ξ, ∑ i,u i ξ=0) :
    (∑ i, smulLeftCLM ℂ (u i) dual)=0 := by
  rw [show (∑ i, smulLeftCLM ℂ (u i) dual)=(∑ i, smulLeftCLM ℂ (u i)) dual by simp only [Fin.sum_univ_three]; rfl,
    ←smulLeftCLM_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => hu i),
    show (fun x : E3 => ∑ i, u i x)=(fun _ => (0:ℂ)) by funext x; exact hz x,smulLeftCLM_const]
  ext f
  change (0:ℂ)*dual f=0
  exact zero_mul _

lemma of_fourier_zero {t : 𝓢'(E3,ℂ)} (ht : 𝓕 t=0) : t=0 := by
  simpa using congrArg (fun u : 𝓢'(E3,ℂ) => 𝓕⁻ u) ht

/-- In the chosen parity-even scheme the trace Ward identity holds across
coincident insertions as a distribution, not only on the punctured chart. -/
theorem stress_trace (k l : Fin 3) : (∑ i, stress i i k l)=0 := by
  apply of_fourier_zero
  rw [fourier_sum]
  simp only [fourier_stress_polynomial,←Finset.smul_sum]
  rw [sum_mult_zero (fun i => poly4_growth i i k l),smul_zero]
  intro ξ
  simp only [poly4_real,←Complex.ofReal_sum,numerator_trace,Complex.ofReal_zero]

/-- Full distributional conservation, with zero contact divergence in this scheme. -/
theorem stress_divergence (j k l : Fin 3) : (∑ i, ∂_{axis i} (stress i j k l))=0 := by
  have he (i : Fin 3) : 𝓕 (∂_{axis i} (stress i j k l)) =
    (2*π*Complex.I*((π:ℂ)^5/6)) • smulLeftCLM ℂ (poly4 i j k l*coord i) dual := by
    rw [fourier_lineDerivOp_eq,fourier_stress_polynomial,map_smul,←mul_smul]
    change _ • smulLeftCLM ℂ (coord i) (smulLeftCLM ℂ (poly4 i j k l) dual) = _
    rw [smulLeftCLM_smulLeftCLM_apply (poly4_growth i j k l) (coord_growth i)]
  apply of_fourier_zero
  rw [fourier_sum]
  simp only [he,←Finset.smul_sum]
  rw [sum_mult_zero (fun i => (poly4_growth i j k l).mul (coord_growth i)),smul_zero]
  intro ξ
  simp only [Pi.mul_apply,poly4_real,coord_apply,←Complex.ofReal_mul,←Complex.ofReal_sum,numerator_radial,Complex.ofReal_zero]

/-- Classical M2 leading stress coefficient from the same integrated flux and
Newton normalization as the sphere saddle. No microscopic ABJM stress
or exact finite-N Ward identity is substituted. -/
theorem m2_stress_coefficient {k N : ℕ} {R ell : ℝ} (hk : 0<k) (hR : 0<R) (hEll : 0<ell)
    (hflux : (6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N) :
    central (R/2) (Gravity.reducedNewton ell R k)=2/π^3*Real.sqrt (2*(k:ℝ)*(N:ℝ)^3) := by
  calc
    _ = 6/π^4*(π*(R/2)^2/(2*Gravity.reducedNewton ell R k)) := by
      unfold central
      field_simp [Real.pi_pos.ne',(Gravity.reducedNewton_pos hEll hR hk).ne']; ring
    _ = _ := by
      rw [Gravity.m2_classical_coefficient hk hR hEll hflux]
      field_simp [Real.pi_pos.ne']; ring

end AdS4CFT3.CFT.Stress
