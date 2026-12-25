import AdS4CFT3.D4FluxActualFormCartanPlaneCharacter
import AdS4CFT3.D4FluxActualFormCartanPureHaarAction

/-! # Actual full Cartan generator character on the true exterior Haar field

The pure geometric exterior-valued Haar plane action and
its original polynomial restriction have been factored
into a dependency-narrow actual geometric construction.
Here identify the true full Cartan generator kernel
with that original bounded Hilbert field action, using
the generator-plane character theorem separately.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormCartanHaarPlaneAction
open D4FluxActualFormCartanPlaneCharacter (geometric_form_character)
open D4FluxActualFormCartanGenerator (formCartan)
open D4FluxActualFormCircleCharacter (phase)
open D4FluxActualHaarFormHilbertRestriction (restrict)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (degree)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

abbrev individual_plane_preserving:=D4FluxActualHaarIndividualPlaneScalarAction.planePreserving
abbrev planeScalarTurn:=D4FluxActualHaarIndividualPlaneScalarAction.scalarTurn
abbrev planePullFunction:=D4FluxActualHaarIndividualPlaneScalarAction.pullFunction
abbrev planeScalarTurn_embed:=D4FluxActualHaarIndividualPlaneScalarAction.scalarTurn_embed
abbrev planeScalarTurn_poly:=D4FluxActualHaarIndividualPlaneScalarAction.scalarTurn_poly
abbrev planeMatrixEntry:=D4FluxActualFormCartanPureHaarAction.planeMatrixEntry
abbrev planeTurnRow:=D4FluxActualFormCartanPureHaarAction.planeTurnRow
abbrev planeHaarTurn:=D4FluxActualFormCartanPureHaarAction.planeHaarTurn
abbrev planeTurn_coordinate:=D4FluxActualFormCartanPureHaarAction.planeTurn_coordinate
abbrev planeTurn_basis:=D4FluxActualFormCartanPureHaarAction.planeTurn_basis
abbrev actual_planeTurn_restrict:=D4FluxActualFormCartanPureHaarAction.actual_planeTurn_restrict

theorem actual_Cartan_Haar_character (p:ℕ) (q:Fin 4→ℤ) {T:Form} (D:degree actual T=(p:ℂ) • T)
    (Q:T∈formCartan q) (a:Fin 4) (t:ℝ):
    planeHaarTurn p a t (restrict p T)=phase (q a) t • restrict p T:=by
  rw [actual_planeTurn_restrict p a t D,geometric_form_character Q a t,map_smul]

end D4FluxActualFormCartanHaarPlaneAction
#print axioms AdS4CFT3.D4FluxActualFormCartanHaarPlaneAction.actual_Cartan_Haar_character
