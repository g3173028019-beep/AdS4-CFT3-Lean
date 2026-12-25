import AdS4CFT3.DiskQESAngularThirdFeedbackLipschitz
import AdS4CFT3.DiskQESAngularDirectFeedbackOnShellCoefficient

/-!
# Quantitative stability of the genuine direct-cutoff on-shell coefficients
At fixed leading physical disk shape, its geometric quartic
coefficient is unchanged when supplied bounded bulk-state
Taylor data vary. The proven full second response controls
the variation of the exact third-order backreaction energy.
Together with the norm-controlled cubic state term, this
gives quantitative continuity of the same coefficients
that arise from the actual direct physical-z entropy limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualPeriodicStateQuadraticCoefficient {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (K : DiskStateHessian):ℝ :=
  inner ℝ (K (diskPhysicalHeightL2 H)) (diskPhysicalHeightL2 H)/2

def actualPeriodicStateCubicCoefficient {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K : DiskStateHessian) (T : DiskStateThirdForce):ℝ :=
  -(‖periodicStateSecondCorrection H P K‖^2/2+graphQuarticValue h₀)+
    inner ℝ (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H)) (diskPhysicalHeightL2 H)/6

theorem actual_state_quadratic_coefficient_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (K L : DiskStateHessian):
    |actualPeriodicStateQuadraticCoefficient H K-actualPeriodicStateQuadraticCoefficient H L|≤
      ‖K-L‖*‖diskPhysicalHeightL2 H‖^2/2 := by
  let z:=diskPhysicalHeightL2 H
  have E:actualPeriodicStateQuadraticCoefficient H K-actualPeriodicStateQuadraticCoefficient H L=
      inner ℝ ((K-L) z) z/2:=by
    unfold actualPeriodicStateQuadraticCoefficient
    change inner ℝ (K z) z/2-inner ℝ (L z) z/2=inner ℝ (K z-L z) z/2
    rw [inner_sub_left]
    ring
  rw [E,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have N:=norm_inner_le_norm (𝕜:=ℝ) ((K-L) z) z
  rw [Real.norm_eq_abs] at N
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact N.trans ((mul_le_mul_of_nonneg_right ((K-L).le_opNorm z) (norm_nonneg _)).trans_eq (by ring))

theorem actual_state_cubic_term_stability {z : DiskGradientL2} (T U : DiskStateThirdForce):
    |inner ℝ (T z z) z-inner ℝ (U z z) z|≤‖T-U‖*‖z‖^3 := by
  have E:inner ℝ (T z z) z-inner ℝ (U z z) z=inner ℝ ((T-U) z z) z:=by
    change _=inner ℝ (T z z-U z z) z
    rw [inner_sub_left]
  rw [E]
  have A:=norm_inner_le_norm (𝕜:=ℝ) ((T-U) z z) z
  rw [Real.norm_eq_abs] at A
  exact A.trans ((mul_le_mul_of_nonneg_right (periodic_state_third_force_bound (T-U) z) (norm_nonneg _)).trans_eq (by ring))

theorem actual_second_feedback_norm_sq_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian):
    |‖periodicStateSecondCorrection H P K‖^2-‖periodicStateSecondCorrection H P L‖^2|≤
      (‖K‖+‖L‖)*‖K-L‖*‖diskPhysicalHeightL2 H‖^2 := by
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateSecondCorrection H P L
  let z:=diskPhysicalHeightL2 H
  have D:|‖u‖-‖v‖|≤‖u-v‖:=abs_norm_sub_norm_le _ _
  have B:‖u-v‖≤‖K-L‖*‖z‖:=(actual_periodic_second_state_hessian_stability H P K L).1
  have X:‖u‖+‖v‖≤(‖K‖+‖L‖)*‖z‖:=
    (add_le_add (periodic_state_second_energy_height_bound H P K) (periodic_state_second_energy_height_bound H P L)).trans_eq (by ring)
  change |‖u‖^2-‖v‖^2|≤_
  rw [show ‖u‖^2-‖v‖^2=(‖u‖-‖v‖)*(‖u‖+‖v‖) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤‖u‖+‖v‖)]
  exact (mul_le_mul (D.trans B) X (by positivity) (by positivity)).trans_eq (by ring)

theorem actual_state_cubic_coefficient_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (K L : DiskStateHessian) (T U : DiskStateThirdForce):
    |actualPeriodicStateCubicCoefficient H P K T-actualPeriodicStateCubicCoefficient H P L U|≤
      (‖K‖+‖L‖)*‖K-L‖*‖diskPhysicalHeightL2 H‖^2/2+‖T-U‖*‖diskPhysicalHeightL2 H‖^3/6 := by
  let z:=diskPhysicalHeightL2 H
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateSecondCorrection H P L
  have E:actualPeriodicStateCubicCoefficient H P K T-actualPeriodicStateCubicCoefficient H P L U=
      -(‖u‖^2-‖v‖^2)/2+(inner ℝ (T z z) z-inner ℝ (U z z) z)/6:=by
    unfold actualPeriodicStateCubicCoefficient u v z
    ring
  rw [E]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
  exact add_le_add
    (div_le_div_of_nonneg_right (actual_second_feedback_norm_sq_stability H P K L) (by norm_num))
    (div_le_div_of_nonneg_right (actual_state_cubic_term_stability T U) (by norm_num))

#print axioms actual_state_quadratic_coefficient_stability
#print axioms actual_state_cubic_coefficient_stability
end AdS4CFT3.DiskQES.Angular
