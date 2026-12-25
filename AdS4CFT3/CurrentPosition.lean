import AdS4CFT3.CurrentDictionary
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Off-diagonal restriction of the transverse current distribution

Two integrations by parts against a compactly supported Schwartz test away
from the insertion show that the distribution defined by transverse
differentiation literally restricts to Iᵢⱼ/|x|⁴. Thus treating it as an
extension of that CFT tensor is a theorem, not a naming convention.
-/
noncomputable section
namespace AdS4CFT3.CFT.Current
open Spin Riesz Real Set Filter MeasureTheory TemperedDistribution Laplacian LineDeriv
open scoped SchwartzMap Topology

lemma sqr_coords (x : E3) : sqr x.ofLp = ‖x‖^2 := by
  rw [sqr_sum,EuclideanSpace.real_norm_sq_eq]

lemma coords_ne {x : E3} (hx : x≠0) : x.ofLp≠0 := by
  intro h; apply hx; ext i; exact congrFun h i

lemma coords_line (x : E3) (i : Fin 3) (t : ℝ) : (x+t • axis i).ofLp=shift x.ofLp i t := by
  ext j
  simp [shift,axis,δ,PiLp.single_apply]
  split_ifs <;> simp_all

lemma cartesian_line {F : X→ℝ} {x : E3} {i : Fin 3} {a : ℝ} (h : PartialAt i F x.ofLp a) :
    HasLineDerivAt ℝ (fun y : E3 => F y.ofLp) a x (axis i) := by
  unfold HasLineDerivAt; simp_rw [coords_line]; exact h

def G0 (x : X) := (sqr x)⁻¹
def G1 (i : Fin 3) (x : X) := -2*x i/(sqr x)^2
def G2 (i j : Fin 3) (x : X) := -2*δ i j/(sqr x)^2+8*x i*x j/(sqr x)^3

lemma G0_has {x : X} (hx : x≠0) (i : Fin 3) : PartialAt i G0 x (G1 i x) := by
  apply ((sqr_has x i).inv (by simpa using (sqr_pos hx).ne')).congr_deriv
  simp only [G1,shift_zero]; ring

lemma G1_has {x : X} (hx : x≠0) (i j : Fin 3) : PartialAt i (G1 j) x (G2 i j x) := by
  have h := ((coord_has x i j).const_mul (-2)).fun_div ((sqr_has x i).fun_pow 2) (by simpa using (pow_ne_zero 2 (sqr_pos hx).ne'))
  apply h.congr_deriv
  simp only [shift_zero,G2]
  field_simp [(sqr_pos hx).ne']
  ring

lemma G0_cont {x : E3} (hx : x≠0) : ContinuousAt (fun y : E3 => G0 y.ofLp) x := by
  simp only [G0,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma G1_cont {x : E3} (hx : x≠0) (i : Fin 3) : ContinuousAt (fun y : E3 => G1 i y.ofLp) x := by
  simp only [G1,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma G2_cont {x : E3} (hx : x≠0) (i j : Fin 3) : ContinuousAt (fun y : E3 => G2 i j y.ofLp) x := by
  simp only [G2,sqr_coords]; fun_prop (disch:=positivity [norm_pos_iff.mpr hx])

lemma compact_derivative (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ)) (k : Fin 3) :
    HasCompactSupport ((∂_{axis k} f : 𝓢(E3,ℂ)):E3→ℂ) :=
  hc.of_isClosed_subset isClosed_closure (SchwartzMap.tsupport_lineDerivOp_subset (axis k) f)

lemma sep_derivative (f : 𝓢(E3,ℂ)) (hs : (0:E3)∉tsupport (f:E3→ℂ)) (k : Fin 3) :
    (0:E3)∉tsupport ((∂_{axis k} f : 𝓢(E3,ℂ)):E3→ℂ) :=
  fun h => hs (SchwartzMap.tsupport_lineDerivOp_subset (axis k) f h)

lemma sep_integrable {g : E3→ℝ} (h : ∀x:E3, x≠0 → ContinuousAt g x)
    (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ)) (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    Integrable (fun x : E3 => g x • f x) := by
  change Integrable (g • (f:E3→ℂ))
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.smul_left (f:=g) hc)
  apply continuous_of_tsupport
  intro x hx
  apply (h x _).smul f.continuous.continuousAt
  rintro rfl
  exact hs (tsupport_smul_subset_right g (f:E3→ℂ) hx)

lemma sep_ibp (m : Fin 3) {g g' : E3→ℝ}
    (hg : ∀x:E3, x≠0 → ContinuousAt g x) (hg' : ∀x:E3, x≠0 → ContinuousAt g' x)
    (hd : ∀ x:E3, x≠0 → HasLineDerivAt ℝ g (g' x) x (axis m))
    (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ)) (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    (∫ x, g x • (∂_{axis m} f) x) = -∫ x, g' x • f x := by
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.lsmul ℝ ℝ) (v:=axis m)
    (sep_integrable hg' f hc hs) (sep_integrable hg _ (compact_derivative f hc m) (sep_derivative f hs m))
    (sep_integrable hg f hc hs)
  · intro x hx; exact hd x (fun he => hs (he ▸ hx))
  · intro x _; exact (f.hasFDerivAt x).hasLineDerivAt (axis m)

theorem base_integral (f : 𝓢(E3,ℂ)) : base f = ∫ x : E3, G0 x.ofLp • f x := by
  rw [distribution_apply,pair]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change power 1 x • f x = G0 x.ofLp • f x
  rw [power,G0,sqr_coords,show -(2*(1:ℝ))= -(2:ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),Real.rpow_two]

lemma hess_position (i j : Fin 3) (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ))
    (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    (∂_{axis i} (∂_{axis j} base)) f = ∫ x : E3, G2 i j x.ofLp • f x := by
  have h₁ := sep_ibp j (fun x hx => G0_cont hx) (fun x hx => G1_cont hx j)
    (fun x hx => cartesian_line (G0_has (coords_ne hx) j)) (∂_{axis i} f) (compact_derivative f hc i) (sep_derivative f hs i)
  have h₂ := sep_ibp i (fun x hx => G1_cont hx j) (fun x hx => G2_cont hx i j)
    (fun x hx => cartesian_line (G1_has (coords_ne hx) i j)) f hc hs
  change base (-(∂_{axis j} (-(∂_{axis i} f)))) = _
  rw [lineDerivOp_neg,neg_neg,base_integral,h₁,h₂,neg_neg]

lemma lap_position (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ))
    (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    (Δ base) f = ∫ x : E3, (∑ m, G2 m m x.ofLp) • f x := by
  rw [TemperedDistribution.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  have he : ((∑ m, ∂_{axis m} (∂_{axis m} base)):𝓢'(E3,ℂ)) f = ∑ m, (∂_{axis m} (∂_{axis m} base)) f := by
    simp only [Fin.sum_univ_three]
    rfl
  change ((∑ m, ∂_{axis m} (∂_{axis m} base)):𝓢'(E3,ℂ)) f = _
  rw [he]
  simp_rw [hess_position _ _ f hc hs]
  rw [← integral_finsetSum]
  · simp only [Finset.sum_smul]
  · intro i _; exact sep_integrable (fun x hx => G2_cont hx i i) f hc hs

lemma coordinate_current {x : X} (hx : x≠0) (i j : Fin 3) :
    (1/4:ℝ)*(δ i j*(∑ m, G2 m m x)-G2 i j x) = vectorTwo 2 x i j := by
  have hh (m : Fin 3) : G2 m m x = -2/(sqr x)^2 + x m^2*(8/(sqr x)^3) := by
    unfold G2; rw [show δ m m=1 by simp [δ]]; ring
  simp_rw [hh,Finset.sum_add_distrib,← Finset.sum_mul,← sqr_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [G2,vectorTwo,reflection,Real.rpow_neg (sqr_pos hx).le,Real.rpow_two]
  field_simp [(sqr_pos hx).ne']
  ring

set_option maxHeartbeats 750000 in
/-- The equality holds for all compactly supported Schwartz tests whose closed
    support misses 0, not merely as an identity of formal pointwise derivatives. -/
theorem current_restricted (i j : Fin 3) (f : 𝓢(E3,ℂ)) (hc : HasCompactSupport (f:E3→ℂ))
    (hs : (0:E3)∉tsupport (f:E3→ℂ)) :
    current i j f = ∫ x : E3, vectorTwo 2 x.ofLp i j • f x := by
  unfold current
  change (1/4:ℂ)*((δ i j:ℂ)*(Δ base) f - (∂_{axis i} (∂_{axis j} base)) f) = _
  rw [lap_position f hc hs,hess_position i j f hc hs]
  have hl : Integrable (fun x : E3 => (∑ m, G2 m m x.ofLp) • f x) := by
    simp_rw [Finset.sum_smul]
    exact integrable_finsetSum _ (fun m _ => sep_integrable (fun x hx => G2_cont hx m m) f hc hs)
  rw [← integral_const_mul,← integral_sub _ (sep_integrable (fun x hx => G2_cont hx i j) f hc hs),← integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:E3)] with x hx
    rw [← coordinate_current (coords_ne hx)]
    simp [Complex.real_smul]; ring
  · exact hl.const_mul _

end AdS4CFT3.CFT.Current
