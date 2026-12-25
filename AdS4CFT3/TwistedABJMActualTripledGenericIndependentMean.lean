import AdS4CFT3.TwistedABJMActualTripledGenericPhysicalMean
import AdS4CFT3.TwistedABJMActualTripledSelectedShapeCompetition

/-! # The actual generic shape-gap source has a genuinely nonzero rank-two term
Integer independence excludes all complementary lower-upper angle pairs.
The exact centered decomposition therefore cannot discard its rank-two
mean channel on the generic nonresonant physical source. -/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.GenericMeanCorrection

theorem actual_independent_mixed_mean_ne_zero(α:Angles)(P:principalAngles α)(C:centralPrincipalAngles α)
    (I0:integerIndependent α):
    meanCorrection (actualPhysicalAngleFugacity (actualTripledMixedAngles (selectedPhysicalChemicalAngle α)))≠0:=by
  intro E
  have P':∀a,0<selectedPhysicalChemicalAngle α a∧selectedPhysicalChemicalAngle α a<Real.pi:=by
    intro a
    unfold selectedPhysicalChemicalAngle
    exact ⟨mul_pos (by positivity) (C a).1,by
      linarith [mul_lt_mul_of_pos_left (C a).2 (by positivity:0<2*Real.pi)]⟩
  have H:=actual_mixed_mean_zero_implies_complement (selectedPhysicalChemicalAngle α) P' E
  have p:0<Real.pi:=Real.pi_pos
  rcases H with H|H
  · unfold selectedPhysicalChemicalAngle at H
    have K:2*α 0+2*α 2=1:=mul_left_cancel₀ Real.pi_ne_zero (by linarith only [H])
    have Z:=I0 2 0 2 1 (by push_cast;linarith)
    omega
  · unfold selectedPhysicalChemicalAngle at H
    have K:2*α 0+2*α 3=1:=mul_left_cancel₀ Real.pi_ne_zero (by linarith only [H])
    have Sum:=P.2
    rw [Fin.sum_univ_four] at Sum
    have Z:=I0 0 2 2 1 (by push_cast;linarith)
    omega

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_independent_mixed_mean_ne_zero
