import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 3, depth 5, J=2, k=1

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ2K1
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 2 5*radialFactor (7/2) 2 5 0*scaleFactor (7/2) 2 0*
      readout ((7/2:ℚ)+0) (2-2*0) (5-0) 0=-365525875/314344210432:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 2 5*radialFactor (7/2) 2 5 1*scaleFactor (7/2) 2 1*
      readout ((7/2:ℚ)+1) (2-2*1) (5-1) 0=-29607595875/1335962894336:=by
  decide +kernel

theorem exact:direct (7/2) 2 5 0=-124644323375/5343851577344:=by
  unfold direct
  rw [show (2-0)/2=(1:ℕ) by decide,min_eq_right (by decide:1≤5),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=shell0
  norm_num at E0
  have E1:=shell1
  norm_num at E1
  rw [E0,E1]
  norm_num

#print axioms exact
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ2K1
