import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 7, depth 4, J=6, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ6K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (11/2) 6 4*radialFactor (11/2) 6 4 0*scaleFactor (11/2) 6 0*
      readout ((11/2:ℚ)+0) (6-2*0) (4-0) 2=111435/4580576:=by
  decide +kernel

theorem shell1:
    clipped (11/2) 6 4*radialFactor (11/2) 6 4 1*scaleFactor (11/2) 6 1*
      readout ((11/2:ℚ)+1) (6-2*1) (4-1) 2=22287/69212:=by
  decide +kernel

theorem shell2:
    clipped (11/2) 6 4*radialFactor (11/2) 6 4 2*scaleFactor (11/2) 6 2*
      readout ((11/2:ℚ)+2) (6-2*2) (4-2) 2=73644/17303:=by
  decide +kernel

theorem exact:direct (11/2) 6 4 2=231902049/50386336:=by
  unfold direct
  rw [show (6-2)/2=(2:ℕ) by decide,min_eq_right (by decide:2≤4),mul_sum]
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
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenClippedJ6K2
