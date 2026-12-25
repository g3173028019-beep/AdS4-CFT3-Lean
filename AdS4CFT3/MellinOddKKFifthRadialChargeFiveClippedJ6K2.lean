import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped physical wave at charge 5, depth 5, J=6, k=2

Evaluate every retained original smaller-spin shell by exact
kernel reduction. The agreement with the regular formula is an
actual separate physical endpoint, not analytic continuation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ6K2
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (9/2) 6 5*radialFactor (9/2) 6 5 0*scaleFactor (9/2) 6 0*
      readout ((9/2:ℚ)+0) (6-2*0) (5-0) 2=955555125/63714906112:=by
  decide +kernel

theorem shell1:
    clipped (9/2) 6 5*radialFactor (9/2) 6 5 1*scaleFactor (9/2) 6 1*
      readout ((9/2:ℚ)+1) (6-2*1) (5-1) 2=242073965/1684769152:=by
  decide +kernel

theorem shell2:
    clipped (9/2) 6 5*radialFactor (9/2) 6 5 2*scaleFactor (9/2) 6 2*
      readout ((9/2:ℚ)+2) (6-2*2) (5-2) 2=894621175/631788432:=by
  decide +kernel

theorem exact:direct (9/2) 6 5 2=3310940897845/2102591901696:=by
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
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ6K2
