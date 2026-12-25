import AdS4CFT3.DiskQESAngularFullFeedbackLipschitz
import AdS4CFT3.DiskQESAngularWeakAreaNormLipschitz
import AdS4CFT3.DiskQESAngularStateTaylorEntropyLipschitz

/-!
# Global Lipschitz control of the actual finite generalized entropy
The actual completed area is the nonpolynomial square-root
defect, not its quartic truncation. The supplied bounded
state Taylor functional is evaluated at the genuine
reconstructed physical height. Their joint variation is
bounded by the actual energy distance and the operator
input changes, with the physical positive ε retained.
For two shape corrections at fixed ε, the universal
vacuum subtraction cancels identically.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def weakStateFiniteEntropyVariationBound {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (K L : DiskStateHessian)
    (T U : DiskStateThirdForce) (u v : periodicPhysicalClosure H P) (eps delta : ℝ):ℝ :=
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  delta*((‖u‖+‖v‖)/eps+boundedStateShapeLipschitzConstant F K T x y)+
    ‖K-L‖*‖y‖^2/2+‖T-U‖*‖y‖^3/6

theorem actual_weak_state_finite_entropy_stability {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (K L : DiskStateHessian)
    (T U : DiskStateThirdForce) (u v : periodicPhysicalClosure H P) {eps delta : ℝ}
    (E : 0<eps) (D : ‖u-v‖≤delta):
    |(-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
      (-2*π/eps+periodicWeakStateShapeEntropy H P F L U v eps)|≤
        weakStateFiniteEntropyVariationBound H P F K L T U u v eps delta := by
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  have Q:‖x-y‖≤delta:=by
    unfold x y
    rw [←map_sub]
    exact (periodic_height_operator_norm_bound H P (u-v)).trans D
  have A:|weakPhysicalAreaDefect u.1-weakPhysicalAreaDefect v.1|/eps≤delta*(‖u‖+‖v‖)/eps:=by
    apply div_le_div_of_nonneg_right _ E.le
    exact (weak_physical_area_norm_lipschitz u.1 v.1).trans
      (mul_le_mul_of_nonneg_right D (by positivity))
  have B:|boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y|≤
      boundedStateShapeLipschitzConstant F K T x y*delta:=
    (bounded_state_taylor_shape_lipschitz F K T x y).trans
      (mul_le_mul_of_nonneg_left Q (bounded_state_shape_lipschitz_constant_nonneg F K T x y))
  have C:|boundedStateTaylorEntropy F K T y-boundedStateTaylorEntropy F L U y|≤
      ‖K-L‖*‖y‖^2/2+‖T-U‖*‖y‖^3/6:=by
    simpa only [sub_self,norm_zero,zero_mul,zero_add] using bounded_state_taylor_input_lipschitz F F K L T U y
  have Z:(-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
      (-2*π/eps+periodicWeakStateShapeEntropy H P F L U v eps)=
      (weakPhysicalAreaDefect u.1-weakPhysicalAreaDefect v.1)/eps+
      (boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y)+
      (boundedStateTaylorEntropy F K T y-boundedStateTaylorEntropy F L U y):=by
    unfold periodicWeakStateShapeEntropy x y
    ring
  rw [Z]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_of_pos E]
  exact (add_le_add (add_le_add A B) C).trans_eq (by unfold weakStateFiniteEntropyVariationBound;ring)

#print axioms actual_weak_state_finite_entropy_stability
end AdS4CFT3.DiskQES.Angular
