import AdS4CFT3.DiskQESAngularPeriodicLeadingEnergyClosure
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The actual reconstructed periodic height as a contraction and its adjoint

The canonical height of a closed periodic gradient is
linear and its actual L² norm is bounded by the physical
Jacobi energy norm. Promote this actual reconstruction to
a bounded linear operator on the complete periodic Hilbert
space. Its Hilbert adjoint turns any supplied L² state
entropy force into the unique physical weak energy
response. This is a useful full-space replacement for a
finite Gram matrix when bounded state variations are known.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def periodicHeightLinear {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    periodicPhysicalClosure H P →ₗ[ℝ] DiskGradientL2 where
  toFun u:=physicalClosureHeight H (periodic_gradient_closure_le H P u.2)
  map_add' u v:=by
    exact physical_closure_height_add H (periodic_gradient_closure_le H P u.2) (periodic_gradient_closure_le H P v.2)
  map_smul' c u:=by
    exact physical_closure_height_scale H (periodic_gradient_closure_le H P u.2) c

def periodicHeightOperator {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h):
    periodicPhysicalClosure H P →L[ℝ] DiskGradientL2 :=
  (periodicHeightLinear H P).mkContinuous 1 (fun u=>by
    change ‖physicalClosureHeight H (periodic_gradient_closure_le H P u.2)‖≤1*‖u‖
    rw [one_mul]
    exact physical_closure_height_norm_bound H (periodic_gradient_closure_le H P u.2))

theorem periodic_height_operator_exact {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P):
    periodicHeightOperator H P u=physicalClosureHeight H (periodic_gradient_closure_le H P u.2) :=rfl

theorem periodic_height_operator_actual {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    periodicHeightOperator H P ⟨diskEnergyVector G,periodic_gradient_mem H P G Q⟩=diskPhysicalHeightL2 G :=
  actual_physical_closure_height_on_vector H G

theorem periodic_height_operator_norm_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (u : periodicPhysicalClosure H P):‖periodicHeightOperator H P u‖≤‖u‖ :=
  physical_closure_height_norm_bound H (periodic_gradient_closure_le H P u.2)

def periodicHeightForce {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) :
    periodicPhysicalClosure H P :=
  (ContinuousLinearMap.adjoint (periodicHeightOperator H P)) F

theorem periodic_height_force_pair {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (v : periodicPhysicalClosure H P):
    inner ℝ (periodicHeightForce H P F) v=inner ℝ F (periodicHeightOperator H P v) :=
  ContinuousLinearMap.adjoint_inner_left (periodicHeightOperator H P) v F

theorem periodic_height_force_energy_bound {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2):‖periodicHeightForce H P F‖≤‖F‖ := by
  let u:=periodicHeightForce H P F
  have E:=periodic_height_force_pair H P F u
  change inner ℝ u u=_ at E
  rw [real_inner_self_eq_norm_sq] at E
  have C:=real_inner_le_norm F (periodicHeightOperator H P u)
  have B:‖F‖*‖periodicHeightOperator H P u‖≤‖F‖*‖u‖:=
    mul_le_mul_of_nonneg_left (periodic_height_operator_norm_bound H P u) (norm_nonneg _)
  have L:‖u‖^2≤‖F‖*‖u‖:=by rw [E];exact C.trans B
  by_contra! Z
  have U:0<‖u‖:=(norm_nonneg _).trans_lt Z
  nlinarith only [L,mul_pos (sub_pos.mpr Z) U]

theorem periodic_leading_response_height_force {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    (⟨diskEnergyVector H,periodic_gradient_mem H P H P⟩:periodicPhysicalClosure H P)=
      -periodicHeightForce H P (infiniteForceL2 D.smooth α) := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  let z:periodicPhysicalClosure H P:=⟨diskEnergyVector H,periodic_gradient_mem H P H P⟩
  let F:=infiniteForceL2 D.smooth α
  let u:=z+periodicHeightForce H P F
  have E:=infinite_periodic_leading_weak_on_closure D α O u.2
  have Z:inner ℝ u u=0:=by
    unfold u;rw [inner_add_left,periodic_height_force_pair]
    exact E
  have N:‖u‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at Z
  have N0:u=0:=norm_eq_zero.mp (by nlinarith only [N,sq_nonneg ‖u‖])
  exact eq_neg_of_add_eq_zero_left N0

#print axioms periodic_height_force_energy_bound
#print axioms periodic_leading_response_height_force
end AdS4CFT3.DiskQES.Angular
