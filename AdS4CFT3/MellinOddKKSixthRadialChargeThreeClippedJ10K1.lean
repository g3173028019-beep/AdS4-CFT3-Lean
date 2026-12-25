import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1Shell0
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1Shell1
/-!
# Actual clipped physical wave at charge 3, depth 6, J=10, k=1

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem exact:direct (7/2) 10 6 8=-9944682527245455/23605123884253184:=by
  unfold direct
  rw [show (10-8)/2=(1:ℕ) by decide,min_eq_right (by decide:1≤6),mul_sum]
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1
