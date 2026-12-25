import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 5, depth 4, J=6, k=3

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ6K3
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (9/2) 6 4*radialFactor (9/2) 6 4 0*scaleFactor (9/2) 6 0*
      readout ((9/2:ℚ)+0) (6-2*0) (4-0) 0=-31500/14734291:=by
  decide +kernel

theorem shell1:
    clipped (9/2) 6 4*radialFactor (9/2) 6 4 1*scaleFactor (9/2) 6 1*
      readout ((9/2:ℚ)+1) (6-2*1) (4-1) 0=-14400/775489:=by
  decide +kernel

theorem shell2:
    clipped (9/2) 6 4*radialFactor (9/2) 6 4 2*scaleFactor (9/2) 6 2*
      readout ((9/2:ℚ)+2) (6-2*2) (4-2) 0=-320000/2600169:=by
  decide +kernel

theorem shell3:
    clipped (9/2) 6 4*radialFactor (9/2) 6 4 3*scaleFactor (9/2) 6 3*
      readout ((9/2:ℚ)+3) (6-2*3) (4-3) 0=-115200000/103140037:=by
  decide +kernel

theorem exact:direct (9/2) 6 4 0=-92900/73689:=by
  unfold direct
  rw [show (6-0)/2=(3:ℕ) by decide,min_eq_right (by decide:3≤4),mul_sum]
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
  rw [E0,E1,E2,E3]
  norm_num

#print axioms exact
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveClippedJ6K3
