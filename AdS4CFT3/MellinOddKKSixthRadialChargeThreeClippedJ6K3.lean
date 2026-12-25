import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 3, depth 6, J=6, k=3

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ6K3
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 6 6*radialFactor (7/2) 6 6 0*scaleFactor (7/2) 6 0*
      readout ((7/2:ℚ)+0) (6-2*0) (6-0) 0=-96577/97016832:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 6 6*radialFactor (7/2) 6 6 1*scaleFactor (7/2) 6 1*
      readout ((7/2:ℚ)+1) (6-2*1) (6-1) 0=-71383/12351680:=by
  decide +kernel

theorem shell2:
    clipped (7/2) 6 6*radialFactor (7/2) 6 6 2*scaleFactor (7/2) 6 2*
      readout ((7/2:ℚ)+2) (6-2*2) (6-2) 0=-71383/2652804:=by
  decide +kernel

theorem shell3:
    clipped (7/2) 6 6*radialFactor (7/2) 6 6 3*scaleFactor (7/2) 6 3*
      readout ((7/2:ℚ)+3) (6-2*3) (6-3) 0=-2442050/13927221:=by
  decide +kernel

theorem exact:direct (7/2) 6 6 0=-163956712517/784381086720:=by
  unfold direct
  rw [show (6-0)/2=(3:ℕ) by decide,min_eq_right (by decide:3≤6),mul_sum]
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ6K3
