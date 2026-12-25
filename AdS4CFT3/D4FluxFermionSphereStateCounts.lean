import AdS4CFT3.D4FluxElevenDimensionalKKFields
import AdS4CFT3.D4FluxInternalRaritaSchwingerProjection

/-! # Number of internal angular states in the two fermion operators

Use the *internal* round-sphere harmonic irreps in Table 3 of
Nilsson–Padellaro–Pope to count signed ordinary spinor and RS harmonics
before any lens projection. The RS tower starts at internal degree
p=1; inserting p=0 as a representation would give a negative first
Dynkin label. Distinguish the fiber rank 48 from the global lowest
multiplicity 160. Each sign has the stated multiplicity, not their
combined count. The Rarita block induces boundary energies 3,9/2
at its two respective lowest levels, rather than extra singletons. -/
noncomputable section
namespace AdS4CFT3.D4FluxFermionSphereStateCounts
open D4FluxElevenDimensionalKKFields (dimension)
def ordinary (p:ℚ):ℚ:=(p+1)*(p+2)*(p+3)*(p+4)*(p+5)*(p+6)/90
def vectorSpin (p:ℚ):ℚ:=p*(p+2)*(p+3)*(p+4)*(p+5)*(p+7)/18
theorem ordinary_irreps (p:ℕ):dimension p 0 1 0=ordinary p ∧dimension p 0 0 1=ordinary p:=by
  unfold dimension ordinary;constructor <;>ring
theorem transverse_irreps (d:ℕ):
    dimension d 1 1 0=vectorSpin (d+1) ∧dimension d 1 0 1=vectorSpin (d+1) :=by
  unfold dimension vectorSpin;constructor <;>ring
theorem lowest:
    ordinary 0=8 ∧ordinary 1=56 ∧vectorSpin 1=160 ∧vectorSpin 2=840 ∧
    D4FluxFreundRubinSpinorMassOperators.energy (D4FluxInternalRaritaSchwingerProjection.mass 1 true)=3 ∧
    D4FluxFreundRubinSpinorMassOperators.energy (D4FluxInternalRaritaSchwingerProjection.mass 1 false)=9/2 :=by
  obtain ⟨a,b⟩:=D4FluxInternalRaritaSchwingerProjection.conformal 1
  norm_num [ordinary,vectorSpin,a,b]
theorem positive_spin (d:ℕ):0<vectorSpin ((d:ℚ)+1):=by unfold vectorSpin;positivity
theorem multiplicity_vs_fiber (d:ℕ):48<vectorSpin ((d:ℚ)+1):=by
  have H:0≤(d:ℚ):=by positivity
  have h:160≤vectorSpin ((d:ℚ)+1):=by
    unfold vectorSpin
    have p:160*18≤((d:ℚ)+1)*(d+1+2)*(d+1+3)*(d+1+4)*(d+1+5)*(d+1+7):=by
      calc 160*18=(1:ℚ)*3*4*5*6*8:=by norm_num
           _≤_:=by gcongr <;>linarith
    linarith
  linarith
end AdS4CFT3.D4FluxFermionSphereStateCounts
#print axioms AdS4CFT3.D4FluxFermionSphereStateCounts.transverse_irreps
