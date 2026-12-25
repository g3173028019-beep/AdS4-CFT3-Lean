import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X0
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X2
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X3
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X4
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X5
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X6
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X0
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X1
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X2
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X3
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X4
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X5
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X6
import AdS4CFT3.MellinOddKKRegularAngularInverse
/-!
# Actual charge 5, depth 4 intermediate finite inverse

All observation numerators are independently evaluated at every
regular spin from the original marked shell. The general inverse
interface cancels their overlapping short rising denominator.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFourthRadialChargeFiveObservationR0X0.numerator J
  | 0,1=>MellinOddKKFourthRadialChargeFiveObservationR0X1.numerator J
  | 0,2=>MellinOddKKFourthRadialChargeFiveObservationR0X2.numerator J
  | 0,3=>MellinOddKKFourthRadialChargeFiveObservationR0X3.numerator J
  | 0,4=>MellinOddKKFourthRadialChargeFiveObservationR0X4.numerator J
  | 0,5=>MellinOddKKFourthRadialChargeFiveObservationR0X5.numerator J
  | 0,6=>MellinOddKKFourthRadialChargeFiveObservationR0X6.numerator J
  | 1,0=>MellinOddKKFourthRadialChargeFiveObservationR1X0.numerator J
  | 1,1=>MellinOddKKFourthRadialChargeFiveObservationR1X1.numerator J
  | 1,2=>MellinOddKKFourthRadialChargeFiveObservationR1X2.numerator J
  | 1,3=>MellinOddKKFourthRadialChargeFiveObservationR1X3.numerator J
  | 1,4=>MellinOddKKFourthRadialChargeFiveObservationR1X4.numerator J
  | 1,5=>MellinOddKKFourthRadialChargeFiveObservationR1X5.numerator J
  | 1,6=>MellinOddKKFourthRadialChargeFiveObservationR1X6.numerator J
  | _,_=>0

theorem obs_exact (u r x:ℕ) (hu:4≤u) (R:r≤1) (X:x≤6):
    observed ((9/2:ℚ)+r) (2*u-2*r) (4-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(9/2+(2*u:ℕ)-4)+x) (8-2*r):=by
  interval_cases r
  · interval_cases x
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]
  · interval_cases x
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFourthRadialChargeFiveObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.shortTerm (9/2) 4 obsNum J r N x

def read (J:ℚ) (r k:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.read (9/2) 4 obsNum J r k

theorem read_exact (u r k:ℕ) (hu:4≤u) (K:1≤k∧k≤1) (R:r≤k):
    readout ((9/2:ℚ)+r) (2*u-2*r) (4-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  unfold read
  apply MellinOddKKRegularAngularInverse.exact (by norm_num) 4 u r k hu (by omega) R
  intro x X
  exact obs_exact u r x hu (by omega) (by omega)

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveInverseData
