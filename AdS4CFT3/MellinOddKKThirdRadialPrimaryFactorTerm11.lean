import AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
/-! Exact factored contribution of third-inward physical radial ancestor 7. -/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm11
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
def term (A J:ℚ):ℚ:=(-simplified A J*X (A+2) J)/factor A J
def num (A J:ℚ):ℚ:=-(A-1)*(2*A-1)*(2*A+1)*(A+J+2)*(2*A+J+3)*(2*A+J+4)*(8*A^3*J^2+32*A^3*J+30*A^3+8*A^2*J^3+36*A^2*J^2+44*A^2*J+10*A^2+2*A*J^4+8*A*J^3+4*A*J^2-14*A*J-12*A-J^4-6*J^3-13*J^2-12*J-4)
def den (A J:ℚ):ℚ:=32*A*(A+1)*(2*J+3)*(2*J+5)*(2*A+2*J+1)*(2*A+2*J+3)^2*(2*A+2*J+5)*(4*A+2*J+1)*(4*A+2*J+3)*(4*A+2*J+7)
set_option maxHeartbeats 3000000 in
theorem exact {A J:ℚ} (hA:5/2<A) (hJ:0≤J):term A J=num A J/den A J:=by
  have A0:0<A:=by linarith
  unfold term num den factor simplified MellinOddKKSecondRadialPrimaryFactor.poly X
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactorTerm11
