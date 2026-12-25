import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! # Quantitative joint dependence of true finite radial linear transfer

For two actual first-order linear exterior systems,
the distance of their solutions is bounded by the
Gronwall factor with the initial-state error and the
operator error times the reference solution norm.
This quantitative estimate is applicable to the
physical polynomial five-cell ODE after moving its
ordinary radial slab to fixed tip-distance coordinates.
It does not rely on analyticity in background parameters.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Set Filter Real
open scoped Topology

theorem finite_linear_transfer_difference_bound
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b K η M δ:ℝ} (Kp:0≤K) (ηp:0≤η) (Mp:0≤M)
    {A B:ℝ→E→L[ℝ]E} {u v:ℝ→E}
    (U:ContinuousOn u (Icc a b)) (V:ContinuousOn v (Icc a b))
    (UJ:∀t∈Ico a b,HasDerivAt u (A t (u t)) t)
    (VJ:∀t∈Ico a b,HasDerivAt v (B t (v t)) t)
    (AB:∀t∈Ico a b,‖A t‖≤K)
    (D:∀t∈Ico a b,‖A t-B t‖≤η)
    (VB:∀t∈Ico a b,‖v t‖≤M)
    (init:‖u a-v a‖≤δ):
    ∀t∈Icc a b,‖u t-v t‖≤gronwallBound δ K (η*M) (t-a):=by
  let f:=u-v
  let f':=fun t=>A t (u t)-B t (v t)
  have C:ContinuousOn f (Icc a b):=U.sub V
  have J:∀t∈Ico a b,HasDerivWithinAt f (f' t) (Ici t) t:=by
    intro t ht
    exact ((UJ t ht).sub (VJ t ht)).hasDerivWithinAt
  apply norm_le_gronwallBound_of_norm_deriv_right_le C J init
  intro t ht
  have e:f' t=A t (u t-v t)+(A t-B t) (v t):=by
    dsimp [f']
    rw [map_sub]
    change A t (u t)-B t (v t)=A t (u t)-A t (v t)+(A t (v t)-B t (v t))
    abel
  rw [e]
  calc
    _≤‖A t (u t-v t)‖+‖(A t-B t) (v t)‖:=norm_add_le _ _
    _≤K*‖u t-v t‖+η*M:=add_le_add
      (((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (AB t ht) (norm_nonneg _)))
      ((((A t-B t)).le_opNorm _).trans (mul_le_mul (D t ht) (VB t ht) (norm_nonneg _) ηp))

theorem joint_finite_linear_transfer_tendsto
    {X E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:Filter X} {a b K M:ℝ} (Kp:0<K) (Mp:0≤M)
    {A:X→ℝ→E→L[ℝ]E} {B:ℝ→E→L[ℝ]E}
    {u:X→ℝ→E} {v:ℝ→E} {δ η:X→ℝ}
    (V:ContinuousOn v (Icc a b))
    (VJ:∀t∈Ico a b,HasDerivAt v (B t (v t)) t)
    (VB:∀t∈Ico a b,‖v t‖≤M)
    (δ0:Tendsto δ F (𝓝 0)) (η0:Tendsto η F (𝓝 0))
    (U:∀ᶠ x in F,ContinuousOn (u x) (Icc a b)∧
      (∀t∈Ico a b,HasDerivAt (u x) (A x t (u x t)) t)∧
      (∀t∈Ico a b,‖A x t‖≤K)∧0≤η x∧
      (∀t∈Ico a b,‖A x t-B t‖≤η x)∧‖u x a-v a‖≤δ x):
    ∀t∈Icc a b,Tendsto (fun x=>u x t) F (𝓝 (v t)):=by
  intro t ht
  have H:Tendsto (fun x=>gronwallBound (δ x) K (η x*M) (t-a)) F (𝓝 0):=by
    simp_rw [gronwallBound_of_K_ne_0 Kp.ne']
    have E0:=((η0.mul_const M).div_const K).mul_const (Real.exp (K*(t-a))-1)
    simpa using (δ0.mul_const (Real.exp (K*(t-a)))).add E0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ H
  filter_upwards [U] with x ⟨C,J,B0,ηp,B1,I⟩
  exact finite_linear_transfer_difference_bound Kp.le ηp Mp C V J VJ B0 B1 VB I t ht

#print axioms finite_linear_transfer_difference_bound
#print axioms joint_finite_linear_transfer_tendsto
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

