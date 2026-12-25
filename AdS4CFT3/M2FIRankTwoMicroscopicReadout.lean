import AdS4CFT3.M2FIRankTwoLocalizedMultitrace
import AdS4CFT3.M2DunklFiniteSphereCubicPair
/-! # The independently measured real-FI rank-two cubic sphere response
The left side is the undeformed-radius mirror integral with its FI
oscillation; the right uses only the Ward and twisted-cyclic readout of
the protected operator algebra at the physical period. Scope: this
ordered cubic pair only, not a classification of all sphere traces. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open M2DunklFinite MassGas

theorem true_cubic_readout_matches_integral (ζ:ℝ)(τ:SphereReadout 2 (fiPeriod ζ)):
    insert ζ M2FIRankTwoCubic.cubicInsertion/partition 1 2 (2*ζ)=
      τ.value (currentJ 2 (fiPeriod ζ) 3 0*currentJ 2 (fiPeriod ζ) 0 3):=by
  rw [actual_cubic_two_point,measured_cubic_sphere_FI];push_cast;ring

#print axioms true_cubic_readout_matches_integral
end AdS4CFT3.M2FIRankTwo
