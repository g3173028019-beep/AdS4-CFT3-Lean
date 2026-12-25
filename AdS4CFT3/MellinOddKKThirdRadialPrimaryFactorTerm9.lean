import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Exact factored contribution of third-inward physical radial ancestor 5. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm9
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
def term (A J:ℚ):ℚ:=(-shiftJ A J*angularDifference A (J+2)*middle (A+1) (J+2))/factor A J
def num (A J:ℚ):ℚ:=(A-1)*(2*A-1)*(J+1)*(J+2)*(2*A+J+3)*(2*A+J+4)*(2*A*J+7*A+J^2+5*J+5)*(4*A^3+8*A^2*J+24*A^2+4*A*J^2+28*A*J+42*A+4*J^2+20*J+23)
def den (A J:ℚ):ℚ:=32*A*(A+1)*(2*J+3)*(2*J+7)*(2*A+2*J+1)*(2*A+2*J+3)^2*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J+3)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den factor shiftJ angularDifference middle
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm9
