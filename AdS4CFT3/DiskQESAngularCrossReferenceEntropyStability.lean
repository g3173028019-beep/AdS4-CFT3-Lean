import AdS4CFT3.DiskQESAngularVaryingLeadingFullFeedback
import AdS4CFT3.DiskQESAngularWeakGeneralizedEntropyLipschitz

/-!
# Actual finite generalized entropy stability across different leading disks
The exact reconstructed physical heights from any two
reference graphs live in one actual L² Hilbert space,
and the nonpolynomial area defects use the same actual
measured energy variables. For fixed bounded Hessian
and third-force inputs and two actual affine state forces,
the entropy difference is controlled by the physical
energy difference plus the change in the affine term.
This also applies to the full perturbative feedback shapes
when their genuine leading-state source changes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def crossReferenceFiniteEntropyVariationBound {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (u : periodicPhysicalClosure H P) (v : periodicPhysicalClosure G Q) (eps delta : ℝ):ℝ :=
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator G Q v
  delta*((‖u‖+‖v‖)/eps+boundedStateShapeLipschitzConstant F K T x y)+‖F-J‖*‖y‖

theorem actual_cross_reference_finite_entropy_stability {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (F J : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (u : periodicPhysicalClosure H P) (v : periodicPhysicalClosure G Q) {eps delta : ℝ}
    (E : 0<eps) (D : ‖u.1-v.1‖≤delta):
    |periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy G Q J K T v eps|≤
      crossReferenceFiniteEntropyVariationBound H P G Q F J K T u v eps delta := by
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator G Q v
  have Q0:‖x-y‖≤delta:=(periodic_height_cross_reference_dist_bound H P G Q u v).trans D
  have A:|weakPhysicalAreaDefect u.1-weakPhysicalAreaDefect v.1|/eps≤delta*(‖u‖+‖v‖)/eps:=by
    apply div_le_div_of_nonneg_right _ E.le
    exact (weak_physical_area_norm_lipschitz u.1 v.1).trans
      (mul_le_mul_of_nonneg_right D (by positivity))
  have B:|boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y|≤
      boundedStateShapeLipschitzConstant F K T x y*delta:=
    (bounded_state_taylor_shape_lipschitz F K T x y).trans
      (mul_le_mul_of_nonneg_left Q0 (bounded_state_shape_lipschitz_constant_nonneg F K T x y))
  have C:|boundedStateTaylorEntropy F K T y-boundedStateTaylorEntropy J K T y|≤‖F-J‖*‖y‖:=by
    rw [show boundedStateTaylorEntropy F K T y-boundedStateTaylorEntropy J K T y=inner ℝ (F-J) y by
      unfold boundedStateTaylorEntropy;rw [inner_sub_left];ring]
    exact real_inner_of_force_norm_bound _ _
  have Z:periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy G Q J K T v eps=
      (weakPhysicalAreaDefect u.1-weakPhysicalAreaDefect v.1)/eps+
      (boundedStateTaylorEntropy F K T x-boundedStateTaylorEntropy F K T y)+
      (boundedStateTaylorEntropy F K T y-boundedStateTaylorEntropy J K T y):=by
    unfold periodicWeakStateShapeEntropy x y
    ring
  rw [Z]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_div,abs_of_pos E]
  exact (add_le_add (add_le_add A B) C).trans_eq (by unfold crossReferenceFiniteEntropyVariationBound;ring)

#print axioms actual_cross_reference_finite_entropy_stability
end AdS4CFT3.DiskQES.Angular
