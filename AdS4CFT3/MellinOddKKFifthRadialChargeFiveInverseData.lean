import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataRadial0
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataRadial1
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataRadial2
/-!
# Actual physical regular inverse, p=5, d=5

The exact observed data and their short rising denominator are
supplied independently from the original physical marked columns.
This finite inverse has no spin-length numerical interpolation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
noncomputable section

theorem obs_exact (u r x:ℕ) (hu:5≤u) (R:r≤2) (X:x≤8) (R2:r=2→x≤6):
    observed ((9/2:ℚ)+r) (2*u-2*r) (5-r) x=
      obsNum (2*u:ℕ) r x/poch (2*(9/2+(2*u:ℕ)-5)+x) (10-2*r):=by
  interval_cases r
  · exact obs_exact0 u x hu X
  · exact obs_exact1 u x hu X
  · exact obs_exact2 u x hu (by omega)

def shortTerm (J:ℚ) (r N x:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.shortTerm (9/2) 5 obsNum J r N x

def read (J:ℚ) (r k:ℕ):ℚ:=
  MellinOddKKRegularAngularInverse.read (9/2) 5 obsNum J r k

theorem read_exact (u r k:ℕ) (hu:5≤u) (K:1≤k∧k≤2) (R:r≤k):
    readout ((9/2:ℚ)+r) (2*u-2*r) (5-r) (2*(u-k))=read (2*u:ℕ) r k:=by
  unfold read
  apply MellinOddKKRegularAngularInverse.exact (by norm_num) 5 u r k hu (by omega) R
  intro x X
  exact obs_exact u r x hu (by omega) (by omega) (fun T=>by omega)

#print axioms read_exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
