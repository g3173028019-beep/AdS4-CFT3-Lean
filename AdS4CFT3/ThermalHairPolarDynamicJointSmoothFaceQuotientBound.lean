import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Shared exact Lipschitz face quotient bound along a joint physical UV filter. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

theorem joint_smooth_BF_face_quotient_bounded
    {X E:Type*} {F:Filter X} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:E→ℝ} {a:E} {x y:X→E} {rho:X→ℝ} {C:ℝ}
    (hf:ContDiffAt ℝ 1 f a)
    (X0:Tendsto x F (𝓝 a)) (Y:Tendsto y F (𝓝 a))
    (Z:∀ᶠ w in F,f (y w)=0) (P:∀ᶠ w in F,0<rho w)
    (B:∀ᶠ w in F,‖x w-y w‖≤C*rho w) (cp:0≤C):
    ∃ K:ℝ,0≤K∧∀ᶠ w in F,‖f (x w)/rho w‖≤K:=by
  obtain ⟨k,t,ht,hk⟩:=hf.exists_lipschitzOnWith
  refine ⟨(k:ℝ)*C,mul_nonneg k.coe_nonneg cp,?_⟩
  filter_upwards [X0.eventually ht,Y.eventually ht,Z,P,B] with w xr yr z p b
  have e:=hk.dist_le_mul (x w) xr (y w) yr
  rw [dist_eq_norm,dist_eq_norm,z,sub_zero] at e
  have h:‖f (x w)‖≤(k:ℝ)*(C*rho w):=e.trans (mul_le_mul_of_nonneg_left b k.coe_nonneg)
  rw [norm_div,Real.norm_of_nonneg p.le]
  apply (div_le_iff₀ p).mpr
  simpa only [mul_assoc] using h

#print axioms joint_smooth_BF_face_quotient_bounded
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
