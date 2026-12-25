import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 3, depth 6, J=4, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ4K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 4 6*radialFactor (7/2) 4 6 0*scaleFactor (7/2) 4 0*
      readout ((7/2:ℚ)+0) (4-2*0) (6-0) 0=1213511/2279079936:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 4 6*radialFactor (7/2) 4 6 1*scaleFactor (7/2) 4 1*
      readout ((7/2:ℚ)+1) (4-2*1) (6-1) 0=173532073/41878093824:=by
  decide +kernel

theorem shell2:
    clipped (7/2) 4 6*radialFactor (7/2) 4 6 2*scaleFactor (7/2) 4 2*
      readout ((7/2:ℚ)+2) (4-2*2) (6-2) 0=100465937/2617380864:=by
  decide +kernel

theorem exact:direct (7/2) 4 6 0=1602920293/37224972288:=by
  unfold direct
  rw [show (4-0)/2=(2:ℕ) by decide,min_eq_right (by decide:2≤6),mul_sum]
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ4K2
