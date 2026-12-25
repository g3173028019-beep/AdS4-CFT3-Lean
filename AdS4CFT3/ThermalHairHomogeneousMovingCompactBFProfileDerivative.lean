import AdS4CFT3.ThermalHairHomogeneousMovingCompactProfileEvaluation

/-! # The actual strong BF parameter pair through a moving compact coordinate

The fixed physical cutoff scalar value and normal may be represented
by differentiable compact profiles evaluated at the parameter-dependent
compact radius x(s,r). The true derivative therefore contains the
frozen-profile spatial motion as well as the Banach profile derivative.
If these motion contributions vanish at the UV endpoint, the ordinary
fixed-areal-radius parameter derivative still has the actual strong
BF pair, including the logarithmically weighted normal remainder.
Unlike the fixed-coordinate lemma, this directly accommodates a
moving horizon compactification.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology
variable {K:Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

theorem moving_BF_value_parameter_profile
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {X:ℝ→ℝ→ℂ}
    {B:ℝ→C(K,ℂ)} {B1:C(K,ℂ)} {x:ℝ→ℝ→K} {uv:K} {move:ℝ→ℂ}
    (UV:Tendsto (x t) atTop (𝓝 uv)) (A:HasDerivAt α α1 t)
    (D:HasDerivAt B B1 t)
    (CX:∀ᶠ r in atTop,ContinuousAt (fun s=>x s r) t)
    (MX:∀ᶠ r in atTop,HasDerivAt (fun s=>B t (x s r)) (move r) t)
    (MU:Tendsto move atTop (𝓝 0))
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,X s r=α s*L r+B s (x s r)):
    Tendsto (fun r=>deriv (fun s=>X s r) t-α1*L r) atTop (𝓝 (B1 uv)):=by
  have L0:=(B1.continuous.continuousAt.tendsto.comp UV).add MU
  rw [add_zero] at L0
  apply L0.congr'
  filter_upwards [CX,MX,E] with r xr mr er
  have H:=((A.mul_const (L r)).fun_add (moving_compact_profile_evaluation_jet D xr mr)).congr_of_eventuallyEq er
  rw [H.deriv]
  simp only [Function.comp_apply]
  ring

theorem moving_BF_normal_parameter_profile
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {N:ℝ→ℝ→ℂ}
    {C:ℝ→C(K,ℂ)} {C1:C(K,ℂ)} {x:ℝ→ℝ→K} {uv:K} {move:ℝ→ℂ}
    (UV:Tendsto (x t) atTop (𝓝 uv)) (A:HasDerivAt α α1 t)
    (D:HasDerivAt C C1 t) (zero:∀ᶠ s in 𝓝 t,C s uv=0)
    (ne:∀ᶠ r in atTop,L r≠0)
    (CX:∀ᶠ r in atTop,ContinuousAt (fun s=>x s r) t)
    (MX:∀ᶠ r in atTop,HasDerivAt (fun s=>C t (x s r)) (move r) t)
    (MU:Tendsto move atTop (𝓝 0))
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(N s r-α s)=C s (x s r)):
    Tendsto (fun r=>L r*(deriv (fun s=>N s r) t-α1)) atTop (𝓝 0):=by
  have c0:C1 uv=0:=(fixed_BF_profile_evaluation_jet D uv).unique
    ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq zero)
  have L0:=(C1.continuous.continuousAt.tendsto.comp UV).add MU
  rw [c0,add_zero] at L0
  apply L0.congr'
  filter_upwards [ne,CX,MX,E] with r nr xr mr er
  have eq:(fun s=>N s r)=ᶠ[𝓝 t](fun s=>α s+C s (x s r)/L r):=by
    filter_upwards [er] with s es
    have H:N s r-α s=C s (x s r)/L r:=(eq_div_iff nr).mpr (by linear_combination es)
    linear_combination H
  have J:=(A.fun_add ((moving_compact_profile_evaluation_jet D xr mr).div_const (L r))).congr_of_eventuallyEq eq
  rw [J.deriv]
  simp only [Function.comp_apply]
  field_simp [nr]
  ring

theorem moving_strong_BF_parameter_pair
    {t:ℝ} {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {X N:ℝ→ℝ→ℂ}
    {B C:ℝ→C(K,ℂ)} {B1 C1:C(K,ℂ)} {x:ℝ→ℝ→K} {uv:K}
    {bmove cmove:ℝ→ℂ}
    (UV:Tendsto (x t) atTop (𝓝 uv)) (A:HasDerivAt α α1 t)
    (Db:HasDerivAt B B1 t) (Dc:HasDerivAt C C1 t)
    (zero:∀ᶠ s in 𝓝 t,C s uv=0) (ne:∀ᶠ r in atTop,L r≠0)
    (CX:∀ᶠ r in atTop,ContinuousAt (fun s=>x s r) t)
    (BM:∀ᶠ r in atTop,HasDerivAt (fun s=>B t (x s r)) (bmove r) t)
    (CM:∀ᶠ r in atTop,HasDerivAt (fun s=>C t (x s r)) (cmove r) t)
    (B0:Tendsto bmove atTop (𝓝 0)) (C0:Tendsto cmove atTop (𝓝 0))
    (Xeq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,X s r=α s*L r+B s (x s r))
    (Neq:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(N s r-α s)=C s (x s r)):
    HasDerivAt (fun s=>B s uv) (B1 uv) t∧
      Tendsto (fun r=>deriv (fun s=>X s r) t-α1*L r) atTop (𝓝 (B1 uv))∧
      Tendsto (fun r=>L r*(deriv (fun s=>N s r) t-α1)) atTop (𝓝 0):=
  ⟨fixed_BF_profile_evaluation_jet Db uv,
    moving_BF_value_parameter_profile UV A Db CX BM B0 Xeq,
    moving_BF_normal_parameter_profile UV A Dc zero ne CX CM C0 Neq⟩

#print axioms moving_strong_BF_parameter_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
