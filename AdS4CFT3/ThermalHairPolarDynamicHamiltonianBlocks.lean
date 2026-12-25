import AdS4CFT3.ThermalHairPolarDynamicLocalHamiltonian

/-!
# Extracting the physical kinetic, drift, and potential blocks

An infinitesimal canonical symplectic identity on all four-vectors
already forces linearity: evaluate against each standard basis
vector. The upper-right kinetic and lower-left potential blocks
are symmetric and the lower-right block is minus the transpose of
the coordinate drift. These are the exact algebraic relations
needed for the coupled S-deformation power identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex

def basisPhase (i : Fin 4):PhaseCell:=fun j=>if j=i then 1 else 0
def entry (A : PhaseCell→PhaseCell) (i j : Fin 4):ℂ:=A (basisPhase j) i

theorem hamiltonian_adjoint_block {A : PhaseCell→PhaseCell} (H : HamiltonianOperator A):
    entry A 2 2= -entry A 0 0 ∧ entry A 2 3= -entry A 1 0 ∧
    entry A 3 2= -entry A 0 1 ∧ entry A 3 3= -entry A 1 1:=by
  have a:=H (basisPhase 0) (basisPhase 2)
  have b:=H (basisPhase 0) (basisPhase 3)
  have c:=H (basisPhase 1) (basisPhase 2)
  have d:=H (basisPhase 1) (basisPhase 3)
  simp [standardForm,alt,basisPhase] at a b c d
  unfold entry
  exact ⟨by linear_combination a,by linear_combination b,by linear_combination c,by linear_combination d⟩

theorem hamiltonian_symmetric_blocks {A : PhaseCell→PhaseCell} (H : HamiltonianOperator A):
    entry A 0 3=entry A 1 2 ∧ entry A 2 1=entry A 3 0:=by
  have a:=H (basisPhase 2) (basisPhase 3)
  have b:=H (basisPhase 0) (basisPhase 1)
  simp [standardForm,alt,basisPhase] at a b
  unfold entry
  exact ⟨by linear_combination -a,by linear_combination b⟩

theorem hamiltonian_coordinate_expansion {A : PhaseCell→PhaseCell} (H : HamiltonianOperator A)
    (u : PhaseCell):
    A u 0=entry A 0 0*u 0+entry A 0 1*u 1+entry A 0 2*u 2+entry A 0 3*u 3 ∧
    A u 1=entry A 1 0*u 0+entry A 1 1*u 1+entry A 1 2*u 2+entry A 1 3*u 3 ∧
    A u 2=entry A 2 0*u 0+entry A 2 1*u 1-entry A 0 0*u 2-entry A 1 0*u 3 ∧
    A u 3=entry A 3 0*u 0+entry A 3 1*u 1-entry A 0 1*u 2-entry A 1 1*u 3:=by
  have a:=H u (basisPhase 2)
  have b:=H u (basisPhase 3)
  have c:=H u (basisPhase 0)
  have d:=H u (basisPhase 1)
  simp [standardForm,alt,basisPhase] at a b c d
  change A u 0+(u 0*entry A 2 2-u 2*entry A 0 2+(u 1*entry A 3 2-u 3*entry A 1 2))=0 at a
  change A u 1+(u 0*entry A 2 3-u 2*entry A 0 3+(u 1*entry A 3 3-u 3*entry A 1 3))=0 at b
  obtain ⟨h,j,k,l⟩:=hamiltonian_adjoint_block H
  obtain ⟨s,t⟩:=hamiltonian_symmetric_blocks H
  rw [h,k] at a
  rw [j,l] at b
  refine ⟨?_,?_,?_,?_⟩
  · rw [s];linear_combination a
  · rw [←s];linear_combination b
  · rw [t];unfold entry;linear_combination -c
  · rw [←t];unfold entry;linear_combination -d

#print axioms hamiltonian_adjoint_block
#print axioms hamiltonian_symmetric_blocks
#print axioms hamiltonian_coordinate_expansion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
