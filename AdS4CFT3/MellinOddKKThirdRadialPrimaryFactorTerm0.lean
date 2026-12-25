import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Exact factored contribution of third-inward physical bare pole 0. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm0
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
def term (A J:ℚ):ℚ:=(rate A J*c0 A*poleThree (A+5/2) J)/factor A J
def num (A J:ℚ):ℚ:=75*(2*A-1)*(2*A+1)*(2*A+3)*(2*A+5)*(2*A+7)*(2*A+9)
def den (A J:ℚ):ℚ:=1024*A*(A+1)*(A+2)*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)^2*(2*A+2*J+5)*(2*A+2*J+7)*(2*A+2*J+9)*(2*A+2*J+11)
set_option maxHeartbeats 3000000 in
theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den factor rate c0 poleThree shiftA
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm0
