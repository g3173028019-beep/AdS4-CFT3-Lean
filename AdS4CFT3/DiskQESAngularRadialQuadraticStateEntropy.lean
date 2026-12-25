import AdS4CFT3.DiskQESAngularRadialAffineExactQESExistence

/-!
# Actual positive local quadratic supplied state entropy
The prescribed non-affine state model here is the actual
physical disk L² height entropy <F0,z>+λ‖z‖²/2.
Its directional force, monotonicity and convexity follow
by true inner-product algebra. No assertion about an
unknown quantum state is necessary or made.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def physicalLocalQuadraticStateEntropy (F0 : DiskGradientL2) (l : ℝ) (z : DiskGradientL2):ℝ :=
  inner ℝ F0 z+l*inner ℝ z z/2

def physicalLocalQuadraticStateForce (F0 : DiskGradientL2) (l : ℝ) (z : DiskGradientL2):DiskGradientL2 :=
  F0+l • z

theorem physical_local_quadratic_state_line_expansion (F0 : DiskGradientL2) (l : ℝ)
    (z w : DiskGradientL2) (s : ℝ):
    physicalLocalQuadraticStateEntropy F0 l (z+s • w)=
      physicalLocalQuadraticStateEntropy F0 l z+
      s*inner ℝ (physicalLocalQuadraticStateForce F0 l z) w+(l*inner ℝ w w/2)*s^2 := by
  unfold physicalLocalQuadraticStateEntropy physicalLocalQuadraticStateForce
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm w z]
  ring

theorem physical_local_quadratic_state_directional_force (F0 : DiskGradientL2) (l : ℝ) (z : DiskGradientL2):
    StateDirectionalForceAt (physicalLocalQuadraticStateEntropy F0 l) z (physicalLocalQuadraticStateForce F0 l z) := by
  intro w
  have E:(fun s:ℝ=>physicalLocalQuadraticStateEntropy F0 l (z+s • w))=
    fun s=>physicalLocalQuadraticStateEntropy F0 l z+s*inner ℝ (physicalLocalQuadraticStateForce F0 l z) w+
      (l*inner ℝ w w/2)*s^2:=funext (physical_local_quadratic_state_line_expansion F0 l z w)
  rw [E]
  have L:=(((hasDerivAt_id (0:ℝ)).mul_const (inner ℝ (physicalLocalQuadraticStateForce F0 l z) w)).const_add
    (physicalLocalQuadraticStateEntropy F0 l z)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (l*inner ℝ w w/2))
  convert L using 1
  · funext s; rfl
  · norm_num

theorem physical_local_quadratic_state_force_monotone (F0 : DiskGradientL2) {l : ℝ} (L : 0≤l):
    MonotonePhysicalStateForce (physicalLocalQuadraticStateForce F0 l) := by
  intro x y
  have E:physicalLocalQuadraticStateForce F0 l x-physicalLocalQuadraticStateForce F0 l y=l • (x-y):=by
    unfold physicalLocalQuadraticStateForce
    module
  rw [E,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_nonneg L (sq_nonneg _)

theorem physical_local_quadratic_state_entropy_convex (F0 : DiskGradientL2) {l : ℝ} (L : 0≤l):
    ConvexOn ℝ univ (physicalLocalQuadraticStateEntropy F0 l) := by
  refine ⟨convex_univ,?_⟩
  intro x X y Y a b A B AB
  have Ex:a • x+b • y=x+b • (y-x):=by
    rw [show a=1-b by linarith only [AB]]
    module
  have Ey:y=x+(1:ℝ) • (y-x):=by simp
  have M:=physical_local_quadratic_state_line_expansion F0 l x (y-x) b
  have K:=physical_local_quadratic_state_line_expansion F0 l x (y-x) 1
  rw [←Ex] at M
  rw [←Ey] at K
  simp only [one_mul,one_pow,smul_eq_mul] at K ⊢
  rw [M,K]
  have Q:0≤l*inner ℝ (y-x) (y-x):=by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg L (sq_nonneg _)
  have C:0≤a*b*(l*inner ℝ (y-x) (y-x)):=mul_nonneg (mul_nonneg A B) Q
  rw [show a=1-b by linarith only [AB]] at C ⊢
  nlinarith only [C]

#print axioms physical_local_quadratic_state_directional_force
#print axioms physical_local_quadratic_state_force_monotone
#print axioms physical_local_quadratic_state_entropy_convex
end AdS4CFT3.DiskQES.Angular
