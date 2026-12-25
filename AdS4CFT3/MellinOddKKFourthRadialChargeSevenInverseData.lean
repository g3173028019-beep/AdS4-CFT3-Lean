import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseDataRadial0
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseDataRadial1
/-!
# Actual physical regular inverse, p=7, d=4

The exact observed data and their short rising denominator are
supplied independently from the original physical marked columns.
This finite inverse has no spin-length numerical interpolation.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
noncomputable section

theorem obs_exact (u r x:ℕ) (hu:4≤u) (R:r≤1) (X:x≤6):
    observed ((11/2:ℚ)+r) (2*u-2*r) (4-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(11/2+(2*u:ℕ)-4)+x) (8-2*r):=by
  interval_cases r
  · exact obs_exact0 u x hu X
  · exact obs_exact1 u x hu X

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.shortTerm (11/2) 4 obsNum J r N x

def read (J:ℚ) (r k:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.read (11/2) 4 obsNum J r k

theorem read_exact (u r k:ℕ) (hu:4≤u) (K:1≤k∧k≤1) (R:r≤k):
    readout ((11/2:ℚ)+r) (2*u-2*r) (4-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  unfold read
  apply MellinOddKKRegularAngularInverse.exact (by norm_num) 4 u r k hu (by omega) R
  intro x X
  exact obs_exact u r x hu (by omega) (by omega)

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
