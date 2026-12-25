import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2Shell0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2Shell1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2Shell2
/-!
# Actual clipped physical wave at charge 3, depth 6, J=10, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem exact:direct (7/2) 10 6 6=3354342959313/883521486848:=by
  unfold direct
  rw [show (10-6)/2=(2:ℕ) by decide,min_eq_right (by decide:2≤6),mul_sum]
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
