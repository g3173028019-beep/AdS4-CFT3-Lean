import AdS4CFT3.DiskQESAngularPeriodicWeakHeightOperator

/-!
# Reference independence of the actual periodic physical completion
The reference finite graph supplies a zero element and
nonempty approximating family, but does not restrict the
actual periodic gradient range. The derived full closed
subspace is therefore independent of the chosen reference.
The completed physical height is also independent, by
uniqueness of its measured L² approximating limit. Finally
the actual Hilbert adjoint response transports exactly
between these equal subspaces. This enables comparing
actual leading solutions with different reference graphs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem periodic_physical_submodule_reference_independent {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    periodicPhysicalSubmodule H P=periodicPhysicalSubmodule G Q := by
  ext u
  rfl

theorem periodic_physical_closure_reference_independent {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):
    periodicPhysicalClosure H P=periodicPhysicalClosure G Q := by
  unfold periodicPhysicalClosure
  rw [periodic_physical_submodule_reference_independent H P G Q]

def periodicPhysicalReferenceTransport {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u : periodicPhysicalClosure H P):periodicPhysicalClosure G Q :=
  ⟨u.1,by rw [←periodic_physical_closure_reference_independent H P G Q];exact u.2⟩

theorem periodic_reference_transport_value {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u : periodicPhysicalClosure H P):
    (periodicPhysicalReferenceTransport H P G Q u).1=u.1:=rfl

theorem periodic_reference_transport_sub {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u v : periodicPhysicalClosure H P):
    periodicPhysicalReferenceTransport H P G Q (u-v)=
      periodicPhysicalReferenceTransport H P G Q u-periodicPhysicalReferenceTransport H P G Q v:=Subtype.ext rfl

theorem periodic_reference_transport_neg {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u : periodicPhysicalClosure H P):
    periodicPhysicalReferenceTransport H P G Q (-u)=-periodicPhysicalReferenceTransport H P G Q u:=Subtype.ext rfl

theorem physical_closure_height_reference_independent {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {v : DiskEnergyHilbert}
    (V : v∈physicalGradientClosure):
    physicalClosureHeight H V=physicalClosureHeight G V := by
  obtain ⟨seq,L⟩:=physical_gradient_closure_has_actual_approximants H V
  exact tendsto_nhds_unique (physical_closure_height_actual_limit H V seq L)
    (physical_closure_height_actual_limit G V seq L)

theorem periodic_height_reference_independent {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g)
    (u : periodicPhysicalClosure H P):
    periodicHeightOperator G Q (periodicPhysicalReferenceTransport H P G Q u)=periodicHeightOperator H P u := by
  rw [periodic_height_operator_exact,periodic_height_operator_exact]
  exact physical_closure_height_reference_independent G H (periodic_gradient_closure_le H P u.2)

theorem periodic_force_reference_independent {h g : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g) (F : DiskGradientL2):
    periodicPhysicalReferenceTransport H P G Q (periodicHeightForce H P F)=periodicHeightForce G Q F := by
  let r:=periodicPhysicalReferenceTransport H P G Q (periodicHeightForce H P F)
  let s:=periodicHeightForce G Q F
  let w:=r-s
  let w':=periodicPhysicalReferenceTransport G Q H P w
  have A:inner ℝ r w=inner ℝ (periodicHeightForce H P F) w':=rfl
  have E:inner ℝ r w=inner ℝ s w:=by
    rw [A,periodic_height_force_pair,periodic_height_force_pair]
    rw [periodic_height_reference_independent G Q H P w]
  have Z:inner ℝ w w=0:=by
    unfold w
    rw [inner_sub_left]
    change inner ℝ r w-inner ℝ s w=0
    rw [E,sub_self]
  have N:‖w‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at Z
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp N))

#print axioms periodic_physical_closure_reference_independent
#print axioms periodic_height_reference_independent
#print axioms periodic_force_reference_independent
end AdS4CFT3.DiskQES.Angular
