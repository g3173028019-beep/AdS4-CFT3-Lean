import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4Shell0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4Shell1
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4Shell2
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4Shell3
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4Shell4
/-!
# Actual clipped physical wave at charge 3, depth 6, J=10, k=4

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem exact:direct (7/2) 10 6 2=426651/35035:=by
  unfold direct
  rw [show (10-2)/2=(4:ℕ) by decide,min_eq_right (by decide:4≤6),mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [←mul_assoc]
  have E0:=shell0
  norm_num at E0
  have E1:=shell1
  norm_num at E1
  have E2:=shell2
  norm_num at E2
  have E3:=shell3
  norm_num at E3
  have E4:=shell4
  norm_num at E4
  rw [E0,E1,E2,E3,E4]
  norm_num

#print axioms exact
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
