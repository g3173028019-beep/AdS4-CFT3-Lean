import AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarAction

/-! # Original scalar Haar and grade-zero pairing under a real plane rotation

The scalar pullback is literally the Mathlib measure-preserving
Lp linear isometry. Its inner-product identity transfers
coordinatewise to the actual existing grade-zero scalar
Hilbert module used by the physical tensor representative.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarPair
open D4FluxActualHaarIndividualPlaneScalarAction
open D4FluxActualScalarPlaneRotation (planePoint)
open D4FluxRealSphereAngularMeasure (HilbScalar)
open D4FluxActualHaarFormHilbertRestriction (H Grade coordinates)
open scoped InnerProductSpace
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

theorem actual_scalar_turn_pair (a:Fin 4) (t:ℝ) (u v:HilbScalar):
    inner ℂ (scalarTurn a t u) (scalarTurn a t v)=inner ℂ u v:=
  (Lp.compMeasurePreservingₗᵢ ℂ (planePoint a t) (planePreserving a t)).inner_map_map u v

theorem actual_scalar_grade_turn_pair (a:Fin 4) (t:ℝ) (u v:H 0):
    inner ℂ (scalarGradeTurn a t u) (scalarGradeTurn a t v)=inner ℂ u v:=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ (coordinates 0 (scalarGradeTurn a t u) s) (coordinates 0 (scalarGradeTurn a t v) s)=
    inner ℂ (coordinates 0 u s) (coordinates 0 v s)
  rw [scalarGrade_coordinate,scalarGrade_coordinate,actual_scalar_turn_pair]

end D4FluxActualHaarIndividualPlaneScalarPair
#print axioms AdS4CFT3.D4FluxActualHaarIndividualPlaneScalarPair.actual_scalar_grade_turn_pair
