import AdS4CFT3.M2DunklFiniteSphereCubicPair
import AdS4CFT3.M2SphereCubicUnitCalibration
/-! # Independent rank-three sphere calibration
The left quantity is fixed by the derived nonlinear current law and
twisted cyclicity. The right quantity is the original normalized gas
integral evaluated by eleven explicit matrix monomials. Only this
observable is compared; the functional on the entire operator image
is not identified with a positive vacuum on polynomial wavefunctions. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
open M2CubicPrimitive M2SphereCubicUnitCalibration M2SphereUncenteredCubicRankThree

theorem rank_three_independent_sphere_match (τ:SphereReadout 3 (-(1/2:ℂ))):
    τ.value (currentJ 3 (-(1/2:ℂ)) 3 0*currentJ 3 (-(1/2:ℂ)) 0 3)=
      (paired (rescaleFields bare) (rescaleFields bare):ℂ):=by
  rw [measured_cubic_sphere_zero,original_unit_sphere_cubic];norm_num

#print axioms rank_three_independent_sphere_match
end AdS4CFT3.M2DunklFinite
