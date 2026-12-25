import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-!
# Actual clipped p3 fourth-depth wave J=2, shift=1

Each original smaller-spin pruned radial shell is evaluated by
exact rational kernel reduction. This is a required new clipped
physical coefficient, not a replay of an earlier spin table or
an extrapolation of the regular-spin formula.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ2K1
open Finset
open MellinOddKKPrunedShellPhysicalTransfer (direct)
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 2 4*radialFactor (7/2) 2 4 0*scaleFactor (7/2) 2 0*
      readout ((7/2:ℚ)+0) (2-2*0) (4-0) 0=-14621035/3630333952:=by
  decide +kernel

theorem shell1:
    clipped (7/2) 2 4*radialFactor (7/2) 2 4 1*scaleFactor (7/2) 2 1*
      readout ((7/2:ℚ)+1) (2-2*1) (4-1) 0=-8772621/113447936:=by
  decide +kernel

theorem exact:direct (7/2) 2 4 0=-295344907/3630333952:=by
  unfold direct
  rw [show (2-0)/2=(1:ℕ) by decide,min_eq_right (by decide:1≤4),mul_sum]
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
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeClippedJ2K1
