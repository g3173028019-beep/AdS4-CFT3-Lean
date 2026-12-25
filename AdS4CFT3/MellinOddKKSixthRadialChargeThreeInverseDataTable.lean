import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X6
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X7
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X8
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X9
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X10
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X6
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X7
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X8
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X9
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X10
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X6
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X7
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X8
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X4
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X5
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X6
import AdS4CFT3.MellinOddKKRegularAngularInverse
/-!
# Physical regular marked observation table, p=3, d=6

Every entry is the exact original angular observation numerator
for the new physical charge/degree, named without duplicating its
definition. The original regular physical inverse can use only
the supported finite x range on each radial shell.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open Finset
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKSixthRadialChargeThreeObservationR0X0.numerator J
  | 0,1=>MellinOddKKSixthRadialChargeThreeObservationR0X1.numerator J
  | 0,2=>MellinOddKKSixthRadialChargeThreeObservationR0X2.numerator J
  | 0,3=>MellinOddKKSixthRadialChargeThreeObservationR0X3.numerator J
  | 0,4=>MellinOddKKSixthRadialChargeThreeObservationR0X4.numerator J
  | 0,5=>MellinOddKKSixthRadialChargeThreeObservationR0X5.numerator J
  | 0,6=>MellinOddKKSixthRadialChargeThreeObservationR0X6.numerator J
  | 0,7=>MellinOddKKSixthRadialChargeThreeObservationR0X7.numerator J
  | 0,8=>MellinOddKKSixthRadialChargeThreeObservationR0X8.numerator J
  | 0,9=>MellinOddKKSixthRadialChargeThreeObservationR0X9.numerator J
  | 0,10=>MellinOddKKSixthRadialChargeThreeObservationR0X10.numerator J
  | 1,0=>MellinOddKKSixthRadialChargeThreeObservationR1X0.numerator J
  | 1,1=>MellinOddKKSixthRadialChargeThreeObservationR1X1.numerator J
  | 1,2=>MellinOddKKSixthRadialChargeThreeObservationR1X2.numerator J
  | 1,3=>MellinOddKKSixthRadialChargeThreeObservationR1X3.numerator J
  | 1,4=>MellinOddKKSixthRadialChargeThreeObservationR1X4.numerator J
  | 1,5=>MellinOddKKSixthRadialChargeThreeObservationR1X5.numerator J
  | 1,6=>MellinOddKKSixthRadialChargeThreeObservationR1X6.numerator J
  | 1,7=>MellinOddKKSixthRadialChargeThreeObservationR1X7.numerator J
  | 1,8=>MellinOddKKSixthRadialChargeThreeObservationR1X8.numerator J
  | 1,9=>MellinOddKKSixthRadialChargeThreeObservationR1X9.numerator J
  | 1,10=>MellinOddKKSixthRadialChargeThreeObservationR1X10.numerator J
  | 2,0=>MellinOddKKSixthRadialChargeThreeObservationR2X0.numerator J
  | 2,1=>MellinOddKKSixthRadialChargeThreeObservationR2X1.numerator J
  | 2,2=>MellinOddKKSixthRadialChargeThreeObservationR2X2.numerator J
  | 2,3=>MellinOddKKSixthRadialChargeThreeObservationR2X3.numerator J
  | 2,4=>MellinOddKKSixthRadialChargeThreeObservationR2X4.numerator J
  | 2,5=>MellinOddKKSixthRadialChargeThreeObservationR2X5.numerator J
  | 2,6=>MellinOddKKSixthRadialChargeThreeObservationR2X6.numerator J
  | 2,7=>MellinOddKKSixthRadialChargeThreeObservationR2X7.numerator J
  | 2,8=>MellinOddKKSixthRadialChargeThreeObservationR2X8.numerator J
  | 3,0=>MellinOddKKSixthRadialChargeThreeObservationR3X0.numerator J
  | 3,1=>MellinOddKKSixthRadialChargeThreeObservationR3X1.numerator J
  | 3,2=>MellinOddKKSixthRadialChargeThreeObservationR3X2.numerator J
  | 3,3=>MellinOddKKSixthRadialChargeThreeObservationR3X3.numerator J
  | 3,4=>MellinOddKKSixthRadialChargeThreeObservationR3X4.numerator J
  | 3,5=>MellinOddKKSixthRadialChargeThreeObservationR3X5.numerator J
  | 3,6=>MellinOddKKSixthRadialChargeThreeObservationR3X6.numerator J
  | _,_=>0

end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
