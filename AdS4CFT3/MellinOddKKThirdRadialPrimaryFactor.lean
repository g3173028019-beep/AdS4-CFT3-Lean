import AdS4CFT3.MellinOddKKThirdRadialClosedSource
import AdS4CFT3.MellinOddKKThirdRadialIntermediateShellForms
import AdS4CFT3.MellinOddKKSecondRadialPrimaryFactor
/-!
# Algebraic third inward physical primary subtraction
The four original bare poles and nine physical ancestor contributions
share the leading angular factor. The depth-three intermediate
wave factors are separately derived from the original marked shell;
this module defines the exact rational reduction to be attached.
-/
namespace AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
open MellinOddKKFirstRadialPublishedFactor (X Y shiftA shiftJ angularDifference)
open MellinOddKKSecondRadialPrimaryFactor (simplified spinFour)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKThirdRadialClosedSource (c0 c1 c2 c3 poleThree reducedThree)
open MellinOddKKSecondRadialClosedSource (poleOne poleTwo)
noncomputable section

def rate (A J:ℚ):ℚ:=shiftA A J*shiftA (A+1) J*shiftA (A+2) J
def spinSix (A J:ℚ):ℚ:=spinFour A J*shiftJ A (J+4)
def X3 (A J:ℚ):ℚ:=(A+J)^2*(2*A+J)*(A+J+1)^2*(A+J+2)^2*
  (2*A+J-1)*(2*A+J+1)*(2*A+J+2)*(2*A+J+3)*(2*A+J+4)/
  (48*(2*A+2*J-1)*(2*A+2*J+1)^2*(2*A+2*J+3)^2*(2*A+2*J+5)*
    (4*A+2*J-1)*(4*A+2*J+1)*(4*A+2*J+3))
def W3 (J:ℚ):ℚ:=-4*J*(J-5)*(J-4)*(J-3)*(J-2)*(J-1)/
  (3*(2*J-5)*(2*J-3)*(2*J-1))
def factor (A J:ℚ):ℚ:=(A+J)*(A+J+1)*(A+J+2)
def source (A J:ℚ):ℚ:=rate A J*reducedThree A J
def subLeading (A J:ℚ):ℚ:=X3 A J+shiftJ A J*wave1 A (J+2)+
  spinFour A J*wave2 A (J+4)+spinSix A J*W3 (J+6)
def subFirst (A J:ℚ):ℚ:=angularDifference A J*highest (A+1) J+
  shiftJ A J*angularDifference A (J+2)*middle (A+1) (J+2)+
  spinFour A J*angularDifference A (J+4)*lowest (J+4)
def subSecond (A J:ℚ):ℚ:=simplified A J*X (A+2) J+
  shiftJ A J*simplified A (J+2)*Y (J+2)
def residue (A J:ℚ):ℚ:=source A J-subLeading A J-subFirst A J-subSecond A J
def poly (A J:ℚ):ℚ:=
  16*A^4*J^3+120*A^4*J^2+284*A^4*J+210*A^4+
  24*A^3*J^4+232*A^3*J^3+810*A^3*J^2+1202*A^3*J+630*A^3+
  12*A^2*J^5+138*A^2*J^4+608*A^2*J^3+1260*A^2*J^2+1186*A^2*J+378*A^2+
  2*A*J^6+24*A*J^5+107*A*J^4+194*A*J^3+23*A*J^2-338*A*J-282*A-
  J^6-15*J^5-94*J^4-315*J^3-589*J^2-570*J-216
def reducedClosed (A J:ℚ):ℚ:=(A-1)*(2*A-1)*(2*A+1)*(2*A+3)*poly A J/
  (96*(A+1)*(A+2)*(2*J+3)*(2*J+5)*(2*J+7)*(2*A+2*J+1)*(2*A+2*J+3)*(2*A+2*J+5)*
    (4*A+2*J+3)*(4*A+2*J+5)*(4*A+2*J+7))
def closed (A J:ℚ):ℚ:=factor A J*reducedClosed A J
end
end AdS4CFT3.MellinOddKKThirdRadialPrimaryFactor
