import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Exact factored contribution of third-inward physical radial ancestor 0. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm4
open MellinOddKKThirdRadialPrimaryFactor
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified spinFour)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKThirdRadialClosedSource (c0 c1 c2 c3 poleThree)
open MellinOddKKSecondRadialClosedSource (poleOne poleTwo)
noncomputable section
def term (A J:ℚ):ℚ:=(-X3 A J)/factor A J
def num (A J:ℚ):ℚ:=-(A+J)*(2*A+J)*(A+J+1)*(A+J+2)*(2*A+J-1)*(2*A+J+1)*(2*A+J+2)*(2*A+J+3)*(2*A+J+4)
def den (A J:ℚ):ℚ:=48*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)^2*(2*A+2*J+5)*(4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3)
set_option maxHeartbeats 3000000 in
theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den factor X3
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm4
