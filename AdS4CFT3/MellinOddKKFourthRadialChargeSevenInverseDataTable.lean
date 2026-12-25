import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X0
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X3
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X4
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X5
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X6
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X0
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X1
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X2
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X3
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X4
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X5
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X6
import AdS4CFT3.MellinOddKKRegularAngularInverse
/-!
# Physical regular marked observation table, p=7, d=4

Every entry is the exact original angular observation numerator
for the new physical charge/degree, named without duplicating its
definition. The original regular physical inverse can use only
the supported finite x range on each radial shell.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
open Finset
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFourthRadialChargeSevenObservationR0X0.numerator J
  | 0,1=>MellinOddKKFourthRadialChargeSevenObservationR0X1.numerator J
  | 0,2=>MellinOddKKFourthRadialChargeSevenObservationR0X2.numerator J
  | 0,3=>MellinOddKKFourthRadialChargeSevenObservationR0X3.numerator J
  | 0,4=>MellinOddKKFourthRadialChargeSevenObservationR0X4.numerator J
  | 0,5=>MellinOddKKFourthRadialChargeSevenObservationR0X5.numerator J
  | 0,6=>MellinOddKKFourthRadialChargeSevenObservationR0X6.numerator J
  | 1,0=>MellinOddKKFourthRadialChargeSevenObservationR1X0.numerator J
  | 1,1=>MellinOddKKFourthRadialChargeSevenObservationR1X1.numerator J
  | 1,2=>MellinOddKKFourthRadialChargeSevenObservationR1X2.numerator J
  | 1,3=>MellinOddKKFourthRadialChargeSevenObservationR1X3.numerator J
  | 1,4=>MellinOddKKFourthRadialChargeSevenObservationR1X4.numerator J
  | 1,5=>MellinOddKKFourthRadialChargeSevenObservationR1X5.numerator J
  | 1,6=>MellinOddKKFourthRadialChargeSevenObservationR1X6.numerator J
  | _,_=>0

end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
