import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataRadial0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataRadial1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataRadial2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataRadial3
/-!
# Actual physical regular inverse, p=3, d=6

The exact observed data and their short rising denominator are
supplied independently from the original physical marked columns.
This finite inverse has no spin-length numerical interpolation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
noncomputable section

theorem obs_exact (u r x:ℕ) (hu:6≤u) (R:r≤3) (X:x≤10) (R2:r=2→x≤8) (R3:r=3→x≤6):
    observed ((7/2:ℚ)+r) (2*u-2*r) (6-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(7/2+(2*u:ℕ)-6)+x) (12-2*r):=by
  interval_cases r
  · exact obs_exact0 u x hu X
  · exact obs_exact1 u x hu X
  · exact obs_exact2 u x hu (by omega)
  · exact obs_exact3 u x hu (by omega)

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.shortTerm (7/2) 6 obsNum J r N x

def read (J:ℚ) (r k:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.read (7/2) 6 obsNum J r k

theorem read_exact (u r k:ℕ) (hu:6≤u) (K:1≤k∧k≤3) (R:r≤k):
    readout ((7/2:ℚ)+r) (2*u-2*r) (6-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  unfold read
  apply MellinOddKKRegularAngularInverse.exact (by norm_num) 6 u r k hu (by omega) R
  intro x X
  exact obs_exact u r x hu (by omega) (by omega) (fun T=>by omega) (fun T=>by omega)

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
