import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X0
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X5
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X6
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X7
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X8
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X0
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X5
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X6
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X7
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X8
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X0
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X1
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X2
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X3
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X4
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X5
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X6
import AdS4CFT3.MellinOddKKRegularAngularInverse
/-!
# Actual charge 3, depth 5 intermediate finite inverse

All observation numerators are independently evaluated at every
regular spin from the original marked shell. The general inverse
interface cancels their overlapping short rising denominator.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
noncomputable section

def obsNum (J:ℚ):ℕ→ℕ→ℚ
  | 0,0=>MellinOddKKFifthRadialChargeThreeObservationR0X0.numerator J
  | 0,1=>MellinOddKKFifthRadialChargeThreeObservationR0X1.numerator J
  | 0,2=>MellinOddKKFifthRadialChargeThreeObservationR0X2.numerator J
  | 0,3=>MellinOddKKFifthRadialChargeThreeObservationR0X3.numerator J
  | 0,4=>MellinOddKKFifthRadialChargeThreeObservationR0X4.numerator J
  | 0,5=>MellinOddKKFifthRadialChargeThreeObservationR0X5.numerator J
  | 0,6=>MellinOddKKFifthRadialChargeThreeObservationR0X6.numerator J
  | 0,7=>MellinOddKKFifthRadialChargeThreeObservationR0X7.numerator J
  | 0,8=>MellinOddKKFifthRadialChargeThreeObservationR0X8.numerator J
  | 1,0=>MellinOddKKFifthRadialChargeThreeObservationR1X0.numerator J
  | 1,1=>MellinOddKKFifthRadialChargeThreeObservationR1X1.numerator J
  | 1,2=>MellinOddKKFifthRadialChargeThreeObservationR1X2.numerator J
  | 1,3=>MellinOddKKFifthRadialChargeThreeObservationR1X3.numerator J
  | 1,4=>MellinOddKKFifthRadialChargeThreeObservationR1X4.numerator J
  | 1,5=>MellinOddKKFifthRadialChargeThreeObservationR1X5.numerator J
  | 1,6=>MellinOddKKFifthRadialChargeThreeObservationR1X6.numerator J
  | 1,7=>MellinOddKKFifthRadialChargeThreeObservationR1X7.numerator J
  | 1,8=>MellinOddKKFifthRadialChargeThreeObservationR1X8.numerator J
  | 2,0=>MellinOddKKFifthRadialChargeThreeObservationR2X0.numerator J
  | 2,1=>MellinOddKKFifthRadialChargeThreeObservationR2X1.numerator J
  | 2,2=>MellinOddKKFifthRadialChargeThreeObservationR2X2.numerator J
  | 2,3=>MellinOddKKFifthRadialChargeThreeObservationR2X3.numerator J
  | 2,4=>MellinOddKKFifthRadialChargeThreeObservationR2X4.numerator J
  | 2,5=>MellinOddKKFifthRadialChargeThreeObservationR2X5.numerator J
  | 2,6=>MellinOddKKFifthRadialChargeThreeObservationR2X6.numerator J
  | _,_=>0

theorem obs_exact (u r x:ℕ) (hu:5≤u) (R:r≤2) (X:x≤8) (R2:r=2→x≤6):
    observed ((7/2:ℚ)+r) (2*u-2*r) (5-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(7/2+(2*u:ℕ)-5)+x) (10-2*r):=by
  interval_cases r
  · interval_cases x
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X7.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR0X8.actual u hu using 1 <;> norm_num [obsNum]
  · interval_cases x
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X7.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR1X8.actual u hu using 1 <;> norm_num [obsNum]
  · have T:x≤6:=R2 rfl
    interval_cases x
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X0.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X1.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X2.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X3.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X4.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X5.actual u hu using 1 <;> norm_num [obsNum]
    · convert MellinOddKKFifthRadialChargeThreeObservationR2X6.actual u hu using 1 <;> norm_num [obsNum]

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.shortTerm (7/2) 5 obsNum J r N x

def read (J:ℚ) (r k:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.read (7/2) 5 obsNum J r k

theorem read_exact (u r k:ℕ) (hu:5≤u) (K:1≤k∧k≤2) (R:r≤k):
    readout ((7/2:ℚ)+r) (2*u-2*r) (5-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  unfold read
  apply MellinOddKKRegularAngularInverse.exact (by norm_num) 5 u r k hu (by omega) R
  intro x X
  exact obs_exact u r x hu (by omega) (by omega) (fun T=>by omega)

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeInverseData
