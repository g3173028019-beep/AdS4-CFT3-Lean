import AdS4CFT3.TwistedABJMActualTripledGenericInteriorWork
import AdS4CFT3.TwistedABJMActualTripledGenericIndependentMean

/-! # Genuine shape-gap source exhibiting strict actual natural-edge work failure
The normalized upper-equal sample α=(1/1000,1/5,799/2000,799/2000)
is positive balanced and has the same strict mixed selected coefficient
competition inequality as the earlier generic nearby source sample.
At this actual source there exists a regular strict natural-strip edge
with negative physical centered four-letter twisted work. This disproves
uniform edgewise dissipativity even within the genuine shape-gap region.
It is only an off-shell local edge obstruction, not a selected-root
Jacobian or interacting pressure counterexample. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def actualGenericWorkSample:Angles:=![1/1000,1/5,799/2000,799/2000]

theorem actual_generic_work_sample_physical:
    principalAngles actualGenericWorkSample∧centralPrincipalAngles actualGenericWorkSample:=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i;fin_cases i <;>norm_num [actualGenericWorkSample]
  · norm_num [actualGenericWorkSample,Fin.sum_univ_four]
  · intro i;fin_cases i <;>norm_num [actualGenericWorkSample]

theorem actual_generic_work_sample_shape_gap:
    9*selectedGenusThreeShapeSquared (actualTripledNormalizedAngles actualGenericWorkSample)<
      selectedGenusThreeShapeSquared actualGenericWorkSample:=by
  norm_num [selectedGenusThreeShapeSquared,actualTripledNormalizedAngles,actualGenericWorkSample,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]

theorem actual_generic_work_sample_angle_eq:
    selectedPhysicalChemicalAngle actualGenericWorkSample=actualUpperEqualSplit (Real.pi/500) (2*Real.pi/5):=by
  funext i
  fin_cases i <;>norm_num [selectedPhysicalChemicalAngle,actualGenericWorkSample,actualUpperEqualSplit] <;>ring

theorem actual_generic_work_sample_negative_edge:
    ∃z:ℂ,let φ:=selectedPhysicalChemicalAngle actualGenericWorkSample
      actualSplitNaturalStrip (actualSplitLowerAngle φ) (actualSplitUpperAngle φ) z∧
      regular (powered 3 (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))) ((actualGenericShiftedLift φ z)^3)∧
      actualShiftedPhysicalWork φ z<0:=by
  rw [actual_generic_work_sample_angle_eq]
  exact actual_upper_equal_strict_interior_negative_work (Real.pi/500) (2*Real.pi/5)
    (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_generic_work_sample_negative_edge
