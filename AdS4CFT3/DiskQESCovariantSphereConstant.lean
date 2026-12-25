import AdS4CFT3.DiskQESCovariantPerimeter

/-!
# Shape-independent finite entropy of a finite, noncircular HRT cone cut

This is the area of the actual Lorentzian surface, with both spatial and
temporal jets, not the area of its spatial projection. The positive
quadratic cutoff crosses z=ε along each angular generator. We subtract
the physical boundary length inside the same angular integral, then
remove ε uniformly. The result is the three-dimensional vacuum sphere
constant for finite quadrupolar distortions, not an all-QFT Markov claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant.Cutoff
open Harmonic

def rimScale (R b M : ℝ) := R/(4*(1+b+M))

theorem family_small {R b M ε ω : ℝ} (P : 0<R) (BM : M<b) (W : |ω|≤M)
    (E : ε∈Ioo (0:ℝ) (rimScale R b M)) : Small R ε b ω := by
  have m:=(abs_nonneg ω).trans W; have b0:=m.trans_lt BM
  have D : 0<4*(1+b+M) := by linarith
  have X:= (lt_div_iff₀ D).mp E.2
  have Xb:=mul_nonneg E.1.le b0.le; have Xm:=mul_nonneg E.1.le m
  have H:=mul_le_mul_of_nonneg_left (W.trans' (le_abs_self ω)) E.1.le
  have H':=mul_le_mul_of_nonneg_left (le_trans (neg_le_neg W) (neg_abs_le ω)) E.1.le
  refine ⟨E.1,P,W.trans_lt BM,?_,?_,?_⟩
  · unfold A; nlinarith only [X,Xb,Xm,H',E.1]
  · unfold B; nlinarith only [X,Xb,Xm,H,E.1]
  · nlinarith only [X,Xb,Xm,E.1]

theorem physical_edge_cont {R ε b : ℝ} {ω : ℝ→ℝ} (V : Continuous ω) (S : ∀φ,Small R ε b (ω φ)) :
    Continuous (fun φ=>edge R ε b (ω φ)) := by
  have a : Continuous (fun φ=>A R ε (ω φ)) := by unfold A; fun_prop
  have h : Continuous (fun φ=>B R ε b (ω φ)) := by unfold B; fun_prop
  have c : Continuous (fun φ=>C ε b (ω φ)) := by unfold C; fun_prop
  unfold edge root
  apply (c.const_mul 2).div (h.add ((h.pow 2).add ((a.const_mul 4).mul c)).sqrt)
  intro φ; exact (add_pos_of_pos_of_nonneg (S φ).linear_pos (sqrt_nonneg _)).ne'

def logGraph (b c s t φ : ℝ) := coneLog (modeCut 2 b c s t φ)
def rayHRT (R b c s σ φ a : ℝ) :=
  ∫t in a..1,surfaceArea t (log R) (logGraph b c s t φ) (nullTime σ (logGraph b c s t φ)) φ
    (deriv (fun x=>logGraph b c s x φ) t) (deriv (logGraph b c s t) φ)
    (σ*exp (logGraph b c s t φ)*deriv (fun x=>logGraph b c s x φ) t)
    (σ*exp (logGraph b c s t φ)*deriv (logGraph b c s t) φ)

def finiteArea (R ε b c s σ : ℝ) := ∫φ in (0:ℝ)..2*π,
  rayHRT R b c s σ φ (edge R ε b (wave 2 c s φ))-R/(ε*(b+wave 2 c s φ))

theorem wave_uniform (c s φ : ℝ) : |wave 2 c s φ|≤|c|+|s| := by
  unfold wave
  calc _≤|c*cos (2*φ)|+|s*sin (2*φ)| := abs_add_le _ _
       _≤_ := by rw [abs_mul,abs_mul]; exact add_le_add
                   (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
                   (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

theorem cutoff_z {R ε b c s σ : ℝ} (φ : ℝ) (P : Small R ε b (wave 2 c s φ)) :
    let t:=edge R ε b (wave 2 c s φ)
    (centerEvent t (log R) (logGraph b c s t φ) (nullTime σ (logGraph b c s t φ)) φ).spatial.z=ε := by
  let ω:=wave 2 c s φ; let t:=edge R ε b ω
  have E:=edge_is_physical P
  have H : modeCut 2 b c s t φ=quadInv b ω t := actual_quadrupole b c s φ E.1
  have q : 0<quadInv b ω t := (sub_pos.mpr P.bound).trans_le (inv_radius_bounds ⟨E.1.1.le,E.1.2.le⟩).1
  change (centerEvent t (log R) (coneLog (modeCut 2 b c s t φ)) (coneTime σ (modeCut 2 b c s t φ)) φ).spatial.z=ε
  rw [H,poincare_depth P.R_pos q]; exact E.2

theorem finite_area_error {R ε b c s σ : ℝ} (unit : σ^2=1) (R0 : 0<R) (B0 : |c|+|s|<b)
    (E : ε∈Ioo (0:ℝ) (rimScale R b (|c|+|s|))) :
    |finiteArea R ε b c s σ+2*π|≤2*π*errorConst R b (|c|+|s|)*ε := by
  let ω:=wave 2 c s
  have W (φ:ℝ) : |ω φ|≤|c|+|s| := wave_uniform c s φ
  have S (φ:ℝ) : Small R ε b (ω φ) := family_small R0 B0 (W φ) E
  have V : Continuous ω := wave_cont _ _ _
  have A:=physical_edge_cont V S
  have EC : Continuous (fun φ=>err R ε b (ω φ) (edge R ε b (ω φ))) := by
    unfold err
    apply (continuous_const.div A (fun φ=>(edge_is_physical (S φ)).1.1.ne')).sub
    apply continuous_const.div ((continuous_const.add V).const_mul ε)
    intro φ; apply mul_ne_zero E.1.ne'; change b+ω φ≠0
    linarith only [(S φ).bound,neg_abs_le (ω φ)]
  have asError : finiteArea R ε b c s σ=(∫φ in (0:ℝ)..2*π,err R ε b (ω φ) (edge R ε b (ω φ)))-2*π := by
    calc finiteArea R ε b c s σ=∫φ in (0:ℝ)..2*π,(err R ε b (ω φ) (edge R ε b (ω φ))-1) := by
           apply intervalIntegral.integral_congr; intro φ _
           change rayHRT R b c s σ φ (edge R ε b (ω φ))-_ = _
           unfold rayHRT; rw [true_ray_area unit (edge_is_physical (S φ)).1]; unfold err; ring
         _=_ := by rw [intervalIntegral.integral_sub (EC.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]; simp
  rw [asError,sub_add_cancel]; exact angular_error_bound ω B0 W S

theorem universal_finite_area {R b c s σ : ℝ} (unit : σ^2=1) (R0 : 0<R) (B0 : |c|+|s|<b) :
    Tendsto (fun ε=>finiteArea R ε b c s σ) (𝓝[>] 0) (𝓝 (-2*π)) := by
  have m : 0≤|c|+|s| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have b0:=m.trans_lt B0
  have δ : 0<rimScale R b (|c|+|s|) := div_pos R0 (by linarith)
  have H : Tendsto (fun ε:ℝ=>2*π*errorConst R b (|c|+|s|)*ε) (𝓝[>] 0) (𝓝 0) := by
    have id0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,id_eq] using id0.const_mul (2*π*errorConst R b (|c|+|s|))
  have T : Tendsto (fun ε=>|finiteArea R ε b c s σ+2*π|) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall (fun _=>abs_nonneg _))
      (by filter_upwards [Ioo_mem_nhdsGT δ] with ε h using finite_area_error unit R0 B0 h)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,neg_mul,sub_neg_eq_add] using T

theorem entropy_constant {R b c s σ L G : ℝ} (unit : σ^2=1) (R0 : 0<R) (B0 : |c|+|s|<b) :
    Tendsto (fun ε=>L^2/(4*G)*finiteArea R ε b c s σ) (𝓝[>] 0) (𝓝 (-(π*L^2/(2*G)))) := by
  convert (universal_finite_area unit R0 B0).const_mul (L^2/(4*G)) using 1; ring

#print axioms cutoff_z
#print axioms universal_finite_area
#print axioms entropy_constant
end AdS4CFT3.DiskQES.Covariant.Cutoff
