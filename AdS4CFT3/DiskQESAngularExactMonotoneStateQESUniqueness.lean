import AdS4CFT3.DiskQESAngularExactWeakAreaStrictMonotonicity
import AdS4CFT3.DiskQESAngularExactWeakQESStationarity
import AdS4CFT3.DiskQESAngularStateResponseLipschitz

/-!
# Conditional exact weak QES uniqueness for monotone state force
The exact nonlinear measured area force is strictly
monotone on the true physical periodic completion. If
the supplied state force on actual reconstructed heights
is monotone (as for a convex differentiable state entropy),
its true Hilbert adjoint feedback cannot cancel the
strict monotone area difference at two distinct solutions.
Thus for ε>0 the exact weak projected QES has at most
one solution. The premise is explicit state monotonicity;
no existence or global convexity of arbitrary QFT entropy
is asserted. The affine positive-semidefinite Hessian
state force is an explicit special case.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def MonotonePhysicalStateForce (F : DiskGradientL2→DiskGradientL2):Prop :=
  ∀x y,0≤ inner ℝ (F x-F y) (x-y)

theorem exact_monotone_state_qes_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2→DiskGradientL2)
    (M : MonotonePhysicalStateForce F) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P)
    (U : exactPeriodicQESResidual H P u (F (periodicHeightOperator H P u)) eps=0)
    (V : exactPeriodicQESResidual H P v (F (periodicHeightOperator H P v)) eps=0):
    u=v := by
  by_contra D
  let w:=u-v
  let x:=periodicHeightOperator H P u
  let y:=periodicHeightOperator H P v
  let a:=exactPeriodicAreaForce H P u
  let b:=exactPeriodicAreaForce H P v
  let f:=periodicHeightForce H P (F x)
  let g:=periodicHeightForce H P (F y)
  have Z:inner ℝ ((eps⁻¹ • a+f)-(eps⁻¹ • b+g)) w=0:=by
    change inner ℝ (exactPeriodicQESResidual H P u (F x) eps-
      exactPeriodicQESResidual H P v (F y) eps) w=0
    rw [U,V,sub_self,inner_zero_left]
  have Q:(eps⁻¹ • a+f)-(eps⁻¹ • b+g)=eps⁻¹ • (a-b)+(f-g):=by module
  rw [Q,inner_add_left,real_inner_smul_left (a-b) w eps⁻¹] at Z
  have A:0< inner ℝ (a-b) w:=exact_periodic_area_force_strict_monotone H P u v D
  have B:0≤ inner ℝ (f-g) w:=by
    unfold f g
    rw [←periodic_height_force_sub,periodic_height_force_pair]
    change 0≤ inner ℝ (F x-F y) (periodicHeightOperator H P (u-v))
    rw [map_sub]
    exact M x y
  have L:=mul_pos (inv_pos.mpr E) A
  linarith only [Z,L,B]

theorem actual_affine_positive_state_force_monotone (F : DiskGradientL2) (K : DiskStateHessian)
    (P : ∀x:DiskGradientL2,0≤ inner ℝ (K x) x):
    MonotonePhysicalStateForce (fun x=>F+K x) := by
  intro x y
  have E:(F+K x)-(F+K y)=K (x-y):=by rw [map_sub];abel
  rw [E]
  exact P (x-y)

theorem exact_affine_positive_state_qes_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (F : DiskGradientL2) (K : DiskStateHessian)
    (A : ∀x:DiskGradientL2,0≤ inner ℝ (K x) x) {eps : ℝ} (E : 0<eps)
    (u v : periodicPhysicalClosure H P)
    (U : exactPeriodicQESResidual H P u (F+K (periodicHeightOperator H P u)) eps=0)
    (V : exactPeriodicQESResidual H P v (F+K (periodicHeightOperator H P v)) eps=0):
    u=v :=
  exact_monotone_state_qes_unique H P (fun z=>F+K z) (actual_affine_positive_state_force_monotone F K A) E u v U V

#print axioms exact_monotone_state_qes_unique
#print axioms exact_affine_positive_state_qes_unique
end AdS4CFT3.DiskQES.Angular
