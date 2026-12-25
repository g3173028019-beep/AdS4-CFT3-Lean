import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped p3 fourth-depth wave J=6, shift=1

Each original smaller-spin pruned radial shell is evaluated by
exact rational kernel reduction. This is a required new clipped
physical coefficient, not a replay of an earlier spin table or
an extrapolation of the regular-spin formula.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ6K1
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 6 4*radialFactor (7/2) 6 4 0*scaleFactor (7/2) 6 0*
      readout ((7/2:ℚ)+0) (6-2*0) (4-0) 4=-89913187/1175961600:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 6 4*radialFactor (7/2) 6 4 1*scaleFactor (7/2) 6 1*
      readout ((7/2:ℚ)+1) (6-2*1) (4-1) 4=-66457573/89830400:=by
  decide +kernel

theorem exact:direct (7/2) 6 4 4=-10558935569/12935577600:=by
  unfold direct
  rw [show (6-4)/2=(1:ℕ) by decide,min_eq_right (by decide:1≤4),mul_sum]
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
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ6K1
