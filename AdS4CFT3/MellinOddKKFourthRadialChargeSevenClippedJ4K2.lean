import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 7, depth 4, J=4, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ4K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (11/2) 4 4*radialFactor (11/2) 4 4 0*scaleFactor (11/2) 4 0*
      readout ((11/2:ℚ)+0) (4-2*0) (4-0) 0=183141/90504128:=by
  decide +kernel

theorem shell1:
    clipped (11/2) 4 4*radialFactor (11/2) 4 4 1*scaleFactor (11/2) 4 1*
      readout ((11/2:ℚ)+1) (4-2*1) (4-1) 0=247095/7199192:=by
  decide +kernel

theorem shell2:
    clipped (11/2) 4 4*radialFactor (11/2) 4 4 2*scaleFactor (11/2) 4 2*
      readout ((11/2:ℚ)+2) (4-2*2) (4-2) 0=585225/899899:=by
  decide +kernel

theorem exact:direct (11/2) 4 4 0=435024747/633528896:=by
  unfold direct
  rw [show (4-0)/2=(2:ℕ) by decide,min_eq_right (by decide:2≤4),mul_sum]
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
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ4K2
