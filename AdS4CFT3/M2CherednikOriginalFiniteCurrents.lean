import AdS4CFT3.M2CherednikFiniteProtectedOPE
import AdS4CFT3.M2CherednikPolarizedSource
import AdS4CFT3.M2DunklFiniteWeylTraceMoments
/-! # Named comparison to the previously formalized finite-rank M2 currents
The older t_{b,a} convention counts momenta first. Its products act on
the full polynomial representation, whereas the physical unit of the
new word-span construction is e. This connector is stated in its exact
operator-image scope and does not identify the full 3D QFT with a
completed deformation algebra without the protected-sector input. -/
noncomputable section
namespace AdS4CFT3.M2CherednikPBW
open M2DunklFinite (averaged mixedTrace)
open GeometricTrace
variable {N:ℕ}

theorem original_current_on_physical_space (c:ℂ)(a b:ℕ):
    symmetricCurrent N c a b=mixedTrace N c b a*averaged N:=by
  rw [current_is_normalized_source,sourceCurrent,M2DunklFinite.mixedTrace,
    Nat.add_comm b a,smul_mul_assoc]
  rfl

#print axioms original_current_on_physical_space
end AdS4CFT3.M2CherednikPBW
