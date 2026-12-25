import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 3, depth 5, J=6, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ6K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 6 5*radialFactor (7/2) 6 5 0*scaleFactor (7/2) 6 0*
      readout ((7/2:ℚ)+0) (6-2*0) (5-0) 2=1834963/88197120:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 6 5*radialFactor (7/2) 6 5 1*scaleFactor (7/2) 6 1*
      readout ((7/2:ℚ)+1) (6-2*1) (5-1) 2=1356277/10105920:=by
  decide +kernel

theorem shell2:
    clipped (7/2) 6 5*radialFactor (7/2) 6 5 2*scaleFactor (7/2) 6 2*
      readout ((7/2:ℚ)+2) (6-2*2) (5-2) 2=1356277/1446984:=by
  decide +kernel

theorem exact:direct (7/2) 6 5 2=4450902209/4074706944:=by
  unfold direct
  rw [show (6-2)/2=(2:ℕ) by decide,min_eq_right (by decide:2≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=shell0
  norm_num at E0
  have E1:=shell1
  norm_num at E1
  have E2:=shell2
  norm_num at E2
  rw [E0,E1,E2]
  norm_num

#print axioms exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ6K2
