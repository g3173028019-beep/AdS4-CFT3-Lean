import AdS4CFT3.MellinOddKKThirdLowWaveClosedAllDepth
import AdS4CFT3.MellinOddKKFourthRadialChargeThreeShellCommon
/-!
# Exact third-lowest wave, p=5, original depth 5

Use the general original physical all-depth formula and specialize
its finite products to this charge and depth. All regular spins are
covered by the exact wave formula; the same-spin wave also applies
to the clipped regime.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveEdgeK3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (head₀ a₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeThreeShellCommon (desc_cast)
noncomputable section

def W (J:ℚ):ℚ:=-J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(528*J^4 + 7392*J^3 + 34760*J^2 + 62216*J + 35085)/((J + 2)*(J + 5)*(J + 6)*(2*J - 5)*(2*J - 3)*(2*J - 1)*(2*J + 17)*(2*J + 19)*(50688*J + 50688))

theorem specialized (J:ℕ) (H:10≤J):MellinOddKKThirdLowWaveClosedAllDepth.wave (9/2) J 3=W J:=by
  unfold MellinOddKKThirdLowWaveClosedAllDepth.wave MellinOddKKLowestWaveShellBalance.common
    MellinOddKKThirdLowShellFactor.constant MellinOddKKThirdLowShellPolynomial.spinDen
    MellinOddKKThirdLowRadialClosed.closed MellinOddKKNearLowestWeightedRadialSum.shifted
    MellinOddKKLowestWaveBalancedRadialSum.parameter MellinOddKKPhysicalContiguousRadialRatio.shiftedRatio
    MellinOddKKPhysicalContiguousRadialRatio.baseRatio MellinOddKKPhysicalContiguousRadialRatio.tailRatio
    MellinOddKKDoubleShiftedRadialSum.doubleRatio MellinOddKKGeneralBalancedRadialTail.closed W
  rw [Nat.cast_sub H]
  push_cast
  rw [desc_cast H]
  norm_num [poch,Nat.factorial,prod_range_succ]
  have HJ:(10:ℚ)≤J:=by exact_mod_cast H
  have T1:0<(J:ℚ)-1:=by linarith
  have T2:0<(J:ℚ)-2:=by linarith
  have T3:0<(J:ℚ)-3:=by linarith
  have T4:0<(J:ℚ)-4:=by linarith
  have T5:0<(J:ℚ)-5:=by linarith
  have T6:0<(J:ℚ)-6:=by linarith
  have T7:0<(J:ℚ)-7:=by linarith
  have T8:0<(J:ℚ)-8:=by linarith
  have T9:0<(J:ℚ)-9:=by linarith
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem actual (j:ℕ) (H:5≤j):transfer 5 0 (2*j) 5 (2*(j-3))=head₀ 5 0 (2*j)*W (2*j:ℕ):=by
  have E:=MellinOddKKThirdLowWaveClosedAllDepth.actual 5 0 j 3 (by norm_num) H
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,a₀,show ((5:ℚ)+4)/2=9/2 by norm_num] at E
  rw [E,specialized (2*j) (by omega)]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveEdgeK3
