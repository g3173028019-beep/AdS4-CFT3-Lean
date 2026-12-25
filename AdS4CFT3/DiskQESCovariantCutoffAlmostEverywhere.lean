import AdS4CFT3.DiskQESCovariantCutoffBand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual moving-cutoff area through a measure-zero set of rim cusps

Uniform O(t) boundary anchoring gives an integrable angle-independent
upper bound on the subtracted ray. At the almost-everywhere angles
with o(t) error, the ray's remaining error vanishes. Dominated
convergence then removes the true Poincaré regulator at the area
level. No smoothness at every crossing angle is needed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.RoughCutoff

theorem error_measurable {F : ℝ→ℝ→ℝ} {b : ℝ→ℝ} (MF : Measurable (fun q:ℝ×ℝ=>F q.1 q.2))
    (MB : Measurable b) (p : ℝ) : Measurable (fun φ=>rayError p (b φ) (F φ)) := by
  unfold rayError
  exact ((family_measurable MF p).sub (measurable_const.div (measurable_const.mul MB))).add measurable_const

theorem perimeter_L1 {b : ℝ→ℝ} (B : Measurable b) {m : ℝ} (mp : 0<m) (mB : ∀φ,m≤b φ) :
    IntervalIntegrable (fun φ=>1/b φ) volume (-π) π := by
  apply (intervalIntegrable_const (c:=1/m)).mono_fun' (measurable_const.div B).aestronglyMeasurable
  apply ae_of_all _; intro φ; change ‖1/b φ‖≤1/m
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (mp.le.trans (mB φ)))]
  exact one_div_le_one_div_of_le mp (mB φ)

theorem integral_error_identity {F : ℝ→ℝ→ℝ} {b : ℝ→ℝ} {p : ℝ} (P : 0<p)
    (U : IntervalIntegrable (fun φ=>1/b φ) volume (-π) π)
    (E : IntervalIntegrable (fun φ=>rayError p (b φ) (F φ)) volume (-π) π) :
    (∫φ in -π..π,rayError p (b φ) (F φ))-2*π=familyArea p F-reducedPerimeter b/p := by
  let e:=fun φ=>rayError p (b φ) (F φ)
  let u:=fun φ=>1/b φ
  have W (φ : ℝ) : ray p (F φ)=(e φ+u φ/p)-1 := by unfold e u rayError; rw [div_div,mul_comm (b φ)]; ring
  unfold familyArea reducedPerimeter; simp_rw [W]
  rw [intervalIntegral.integral_sub (f:=fun φ=>e φ+u φ/p) (g:=fun _=>1) (E.add (U.div_const _)) intervalIntegrable_const,
    intervalIntegral.integral_add (f:=e) (g:=fun φ=>u φ/p) E (U.div_const _),
    intervalIntegral.integral_div,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one,sub_neg_eq_add]
  change (∫φ in -π..π,e φ)-2*π=_; unfold u; ring

theorem ae_finite_area {F : ℝ→ℝ→ℝ} {b : ℝ→ℝ} (MF : Measurable (fun q:ℝ×ℝ=>F q.1 q.2))
    (MB : Measurable b) {m M K : ℝ} (mp : 0<m) (kp : 0≤K)
    (B : ∀φ,b φ∈Icc m M) (V : ∀φ t,t∈Ioc (0:ℝ) 1→F φ t∈Icc m M)
    (uniform : ∀φ t,t∈Ioc (0:ℝ) 1→|F φ t-b φ|≤K*t)
    (flat : ∀ᵐ φ:ℝ,∀k>0,∃δ>0,∀t∈Ioo (0:ℝ) δ,|F φ t-b φ|≤k*t) :
    Tendsto (fun p=>familyArea p F-reducedPerimeter b/p) (𝓝[>] (0:ℝ)) (𝓝 (-2*π)) := by
  let e:=fun p φ=>rayError p (b φ) (F φ)
  let G:=responseBound m M*K
  have M0:=mp.trans_le ((B 0).1.trans (B 0).2)
  have J : ∀ᶠ p in 𝓝[>] (0:ℝ),∀φ,|e p φ|≤G := by
    filter_upwards [self_mem_nhdsWithin,window_eventual (K:=K) (M:=M) mp] with p (P:0<p) S
    intro φ; exact window_error P mp (B φ) (V φ) kp (fun t T _=>uniform φ t T) S.1 S.2
  have L : Tendsto (fun p=>∫φ in -π..π,e p φ) (𝓝[>] (0:ℝ)) (𝓝 (∫_φ in -π..π,(0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>G)
    · exact Eventually.of_forall (fun p=>(error_measurable MF MB p).aestronglyMeasurable)
    · filter_upwards [J] with p H
      exact ae_of_all _ (fun φ _=>by rw [Real.norm_eq_abs]; exact H φ)
    · exact intervalIntegrable_const
    · filter_upwards [flat] with φ H
      intro _; exact scaled_ray_vanish mp (B φ) (V φ) H
  simp only [intervalIntegral.integral_zero] at L
  have Z:=L.sub_const (2*π); rw [zero_sub,←neg_mul] at Z
  apply Z.congr'; filter_upwards [J,self_mem_nhdsWithin] with p H (P:0<p)
  have U:=perimeter_L1 MB mp (fun φ=>(B φ).1)
  apply integral_error_identity P U
  apply (intervalIntegrable_const (c:=G)).mono_fun' (error_measurable MF MB p).aestronglyMeasurable
  exact ae_of_all _ fun φ=>by change ‖e p φ‖≤G; rw [Real.norm_eq_abs]; exact H φ

#print axioms integral_error_identity
#print axioms ae_finite_area
end AdS4CFT3.DiskQES.RoughCutoff
