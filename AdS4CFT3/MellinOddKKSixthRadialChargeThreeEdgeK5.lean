import AdS4CFT3.MellinOddKKNearLowestWaveClosedAllDepth
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
/-!
# Exact near-lowest wave, p=3, original depth 6

Use the general original physical all-depth formula and specialize
its finite products to this charge and depth. All regular spins are
covered by the exact wave formula; the same-spin wave also applies
to the clipped regime.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def W (J:ℚ):ℚ:=-J*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 1)*(J + 6)*(J + 7)*(28*J^2 + 56*J - 207)/((2*J - 9)*(2*J - 7)*(2*J - 5)*(2*J - 3)*(2*J - 1)*(2*J + 13)*(840*J + 3360))

theorem specialized (J:ℕ) (H:12≤J):MellinOddKKNearLowestWaveClosedAllDepth.wave (7/2) J 5=W J:=by
  unfold MellinOddKKNearLowestWaveClosedAllDepth.wave MellinOddKKLowestWaveShellBalance.common
    MellinOddKKNearLowestShellWeight.common MellinOddKKNearLowestWeightedRadialSum.closed
    MellinOddKKNearLowestWeightedRadialSum.balanced MellinOddKKNearLowestWeightedRadialSum.shifted
    MellinOddKKLowestWaveBalancedRadialSum.parameter MellinOddKKPhysicalContiguousRadialRatio.shiftedRatio
    MellinOddKKPhysicalContiguousRadialRatio.baseRatio MellinOddKKPhysicalContiguousRadialRatio.tailRatio W
  rw [desc_cast H]
  norm_num [poch,Nat.factorial,prod_range_succ]
  have HJ:(12:ℚ)≤J:=by exact_mod_cast H
  have T1:0<(J:ℚ)-1:=by linarith
  have T2:0<(J:ℚ)-2:=by linarith
  have T3:0<(J:ℚ)-3:=by linarith
  have T4:0<(J:ℚ)-4:=by linarith
  have T5:0<(J:ℚ)-5:=by linarith
  have T6:0<(J:ℚ)-6:=by linarith
  have T7:0<(J:ℚ)-7:=by linarith
  have T8:0<(J:ℚ)-8:=by linarith
  have T9:0<(J:ℚ)-9:=by linarith
  have T10:0<(J:ℚ)-10:=by linarith
  have T11:0<(J:ℚ)-11:=by linarith
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem actual (j:ℕ) (H:6≤j):transfer 3 0 (2*j) 6 (2*(j-5))=head₀ 3 0 (2*j)*W (2*j:ℕ):=by
  have E:=MellinOddKKNearLowestWaveClosedAllDepth.actual 3 0 j 5 (by norm_num) H
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((3:ℚ)+4)/2=7/2 by norm_num] at E
  rw [E,specialized (2*j) (by omega)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeEdgeK5
