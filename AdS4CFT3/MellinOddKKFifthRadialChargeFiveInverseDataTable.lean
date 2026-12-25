import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X0
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X2
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X3
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X4
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X5
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X6
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X7
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X8
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X0
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X2
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X3
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X4
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X5
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X6
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X7
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X8
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X0
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X2
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X3
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X4
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X5
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X6
import AdS4CFT3.MellinOddKKRegularAngularInverse
/-!
# Physical regular marked observation table, p=5, d=5

Every entry is the exact original angular observation numerator
for the new physical charge/degree, named without duplicating its
definition. The original regular physical inverse can use only
the supported finite x range on each radial shell.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
open Finset
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFifthRadialChargeFiveObservationR0X0.numerator J
  | 0,1=>MellinOddKKFifthRadialChargeFiveObservationR0X1.numerator J
  | 0,2=>MellinOddKKFifthRadialChargeFiveObservationR0X2.numerator J
  | 0,3=>MellinOddKKFifthRadialChargeFiveObservationR0X3.numerator J
  | 0,4=>MellinOddKKFifthRadialChargeFiveObservationR0X4.numerator J
  | 0,5=>MellinOddKKFifthRadialChargeFiveObservationR0X5.numerator J
  | 0,6=>MellinOddKKFifthRadialChargeFiveObservationR0X6.numerator J
  | 0,7=>MellinOddKKFifthRadialChargeFiveObservationR0X7.numerator J
  | 0,8=>MellinOddKKFifthRadialChargeFiveObservationR0X8.numerator J
  | 1,0=>MellinOddKKFifthRadialChargeFiveObservationR1X0.numerator J
  | 1,1=>MellinOddKKFifthRadialChargeFiveObservationR1X1.numerator J
  | 1,2=>MellinOddKKFifthRadialChargeFiveObservationR1X2.numerator J
  | 1,3=>MellinOddKKFifthRadialChargeFiveObservationR1X3.numerator J
  | 1,4=>MellinOddKKFifthRadialChargeFiveObservationR1X4.numerator J
  | 1,5=>MellinOddKKFifthRadialChargeFiveObservationR1X5.numerator J
  | 1,6=>MellinOddKKFifthRadialChargeFiveObservationR1X6.numerator J
  | 1,7=>MellinOddKKFifthRadialChargeFiveObservationR1X7.numerator J
  | 1,8=>MellinOddKKFifthRadialChargeFiveObservationR1X8.numerator J
  | 2,0=>MellinOddKKFifthRadialChargeFiveObservationR2X0.numerator J
  | 2,1=>MellinOddKKFifthRadialChargeFiveObservationR2X1.numerator J
  | 2,2=>MellinOddKKFifthRadialChargeFiveObservationR2X2.numerator J
  | 2,3=>MellinOddKKFifthRadialChargeFiveObservationR2X3.numerator J
  | 2,4=>MellinOddKKFifthRadialChargeFiveObservationR2X4.numerator J
  | 2,5=>MellinOddKKFifthRadialChargeFiveObservationR2X5.numerator J
  | 2,6=>MellinOddKKFifthRadialChargeFiveObservationR2X6.numerator J
  | _,_=>0

end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
