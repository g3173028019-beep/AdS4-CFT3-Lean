import AdS4CFT3.DiskQESAngularSmoothLinearSourceRepresentatives

/-!
# Actual physical small-amplitude state-force convergence in L²
The true nonlinear manufactured state force of εψ differs
from the actual physical Jacobi force of ψ by a norm
bounded by ε² times a compact continuous L² coefficient.
All three quantities are genuine measured disk L² classes;
the estimate follows from the exact physical pointwise
source rather than an unverified formal Taylor series.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def smoothCompactStateErrorCoefficient (ψ : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  (|smoothCompactLinearSourceRepresentative ψ x| * smoothCompactGramField ψ x+
    |smoothCompactGramWorkRepresentative ψ x|)/2

theorem smooth_compact_linear_source_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (smoothCompactLinearSourceRepresentative ψ) 2 diskMeasure:=
  actual_compact_chart_continuous_support_memLp (smooth_compact_source_representatives_continuous C A B S).1
    (fun x X=>(smooth_compact_source_representatives_support C A B S X).1)

theorem smooth_compact_state_error_coefficient_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0):
    MemLp (smoothCompactStateErrorCoefficient ψ) 2 diskMeasure := by
  obtain ⟨R,T⟩:=smooth_compact_source_representatives_continuous C A B S
  have G:Continuous (smoothCompactGramField ψ):=(smooth_compact_linear_fields_contDiff C A B S).2.2.continuous
  apply actual_compact_chart_continuous_support_memLp
    ((R.abs.mul G).add T.abs |>.div_const 2)
  intro x X
  obtain ⟨J,K⟩:=smooth_compact_source_representatives_support C A B S X
  change (|smoothCompactLinearSourceRepresentative ψ x| * smoothCompactGramField ψ x+|smoothCompactGramWorkRepresentative ψ x|)/2=0
  rw [J,K]
  simp

theorem smooth_scaled_compact_source_memLp {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) (eps : ℝ):
    MemLp (smoothScaledCompactStateSource ψ eps) 2 diskMeasure := by
  have D:=smooth_scaled_compact_chart_contDiff C eps
  have K:∀x:ℝ×ℝ,x.1∉Icc a b→smoothScaledCompactChart ψ eps x=0:=by
    intro x X
    unfold smoothScaledCompactChart
    rw [S x X,mul_zero]
  have R:=smooth_compact_radial_div_memLp D A B K
  have T:=smooth_compact_angular_div_memLp D A B K
  have H:=(R.add T).const_mul eps⁻¹
  have E:smoothScaledCompactStateSource ψ eps=fun x=>eps⁻¹*
      ((compactCurrentRadialDiv (smoothCompactRadialCurrent (smoothScaledCompactChart ψ eps))+
        compactCurrentAngularDiv (smoothCompactAngularCurrent (smoothScaledCompactChart ψ eps))) x):=by
    funext x
    unfold smoothScaledCompactStateSource compatibleNonradialFluxSource
    rw [Pi.add_apply,div_eq_mul_inv,mul_comm]
  rw [E]
  exact H

theorem actual_smooth_scaled_state_source_L2_quadratic_error {ψ : ℝ×ℝ→ℝ} (C : ContDiff ℝ 2 ψ)
    {a b : ℝ} (A : 0<a) (B : b<1) (S : ∀x:ℝ×ℝ,x.1∉Icc a b→ψ x=0) {eps : ℝ} (E : eps≠0):
    ‖(smooth_scaled_compact_source_memLp C A B S eps).toLp (smoothScaledCompactStateSource ψ eps)-
      (smooth_compact_linear_source_memLp C A B S).toLp (smoothCompactLinearSourceRepresentative ψ)‖≤
      eps^2*‖(smooth_compact_state_error_coefficient_memLp C A B S).toLp (smoothCompactStateErrorCoefficient ψ)‖:=by
  let F:DiskGradientL2:=(smooth_scaled_compact_source_memLp C A B S eps).toLp (smoothScaledCompactStateSource ψ eps)
  let L:DiskGradientL2:=(smooth_compact_linear_source_memLp C A B S).toLp (smoothCompactLinearSourceRepresentative ψ)
  let V:DiskGradientL2:=(smooth_compact_state_error_coefficient_memLp C A B S).toLp (smoothCompactStateErrorCoefficient ψ)
  change ‖F-L‖≤eps^2*‖V‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(smooth_scaled_compact_source_memLp C A B S eps).coeFn_toLp,
    (smooth_compact_linear_source_memLp C A B S).coeFn_toLp,
    (smooth_compact_state_error_coefficient_memLp C A B S).coeFn_toLp,
    Lp.coeFn_sub F L,ae_actual_depth] with x H J K T X
  change F x=_ at H
  change L x=_ at J
  change V x=_ at K
  rw [T,Pi.sub_apply,H,J,K,Real.norm_eq_abs,Real.norm_eq_abs]
  obtain ⟨L0,C0⟩:=smooth_compact_source_representatives_actual C A B S X
  have G0: smoothCompactGramField ψ x=graphNorm (compactChartGraph ψ) x.1 x.2:=
    (smooth_compact_linear_fields_actual C X).2.2
  unfold smoothCompactStateErrorCoefficient
  have N:0≤graphNorm (compactChartGraph ψ) x.1 x.2:=K_nonneg X _ _
  rw [L0,C0,G0,abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) N) (abs_nonneg _)) (by norm_num))]
  calc
    _≤_:=smooth_scaled_compact_state_source_pointwise_error C E X
    _=_:=by ring

#print axioms actual_smooth_scaled_state_source_L2_quadratic_error
end AdS4CFT3.DiskQES.Angular
