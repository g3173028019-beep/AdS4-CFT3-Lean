import AdS4CFT3.TwistedABJMActualReflectionSelectedPressureObstruction
/-! # Current original universal orbital weight is exactly the original handle

The actual g=3,n_a=−1 orbital term is the original
handleElement, not merely equal in norm or a selected
saddle proxy. This verifies the current half-lift and Weyl
quotient conventions at the precise endpoint used by the
selected-coefficient competition argument. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem principal_universal_actual_orbital_is_original_handle
    {θ:Angles}(P:principalAngles θ)(z:ActiveOriginalPoint N k 1 (phaseFugacity θ)):
    physicalWeylOrbitalWeight 3 universalThreePhysicalFlux universal_three_physical_flux_balanced
      (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ) (Quotient.mk _ z)=
      handleElement k 1 (phaseFugacity θ) (lowerTuple z.val) (upperTuple z.val):=by
  change actualAllGenusLiftedTerm 3 (fun _=>-1) k 1 (phaseFugacity θ) (principalHalfFugacity θ)
    z.val (chosenLowerGaugeLift z.val) (chosenUpperGaugeLift z.val)=_
  exact actual_universal_lifted_term_is_original_handle (principal_half_fugacity_valid P) z.val
    (chosenLowerGaugeLift z.val) (chosenUpperGaugeLift z.val)
    (chosenLowerGaugeLift_square z.val) (chosenUpperGaugeLift_square z.val)
    z.property.1.2.2.1.1 z.property.1.2.2.1.2.1

theorem principal_universal_actual_orbital_log_handle
    {θ:Angles}(P:principalAngles θ)(z:ActiveOriginalPoint N k 1 (phaseFugacity θ)):
    principalUniversalOrbitalScaledLog P (Quotient.mk _ z)=
      Real.log ‖handleElement k 1 (phaseFugacity θ) (lowerTuple z.val) (upperTuple z.val)‖/physicalExtensiveScale N:=by
  unfold principalUniversalOrbitalScaledLog
  rw [principal_universal_actual_orbital_is_original_handle P z]

#print axioms principal_universal_actual_orbital_is_original_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
