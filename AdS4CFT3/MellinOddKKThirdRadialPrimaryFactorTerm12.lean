import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Exact factored contribution of third-inward physical radial ancestor 8. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm12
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
def term (A J:ℚ):ℚ:=(-shiftJ A J*simplified A (J+2)*Y (J+2))/factor A J
def num (A J:ℚ):ℚ:=(A-1)*(2*A-1)*(2*A+1)*(J+1)*(J+2)*(A+J+3)*(8*A^3*J^2+64*A^3*J+126*A^3+8*A^2*J^3+84*A^2*J^2+284*A^2*J+306*A^2+2*A*J^4+24*A*J^3+100*A*J^2+162*A*J+72*A-J^4-14*J^3-73*J^2-168*J-144)
def den (A J:ℚ):ℚ:=32*A*(A+1)*(2*J+3)*(2*J+7)*(2*J+9)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+5)*(2*A+2*J+7)*(4*A+2*J+5)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den factor shiftJ simplified MellinOddKKSecondRadialPrimaryFactor.poly Y
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm12
