import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
/-! Actual original complete physical transfers, p=7, depth=4. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKFourthRadialChargeSevenAllWaves.W
theorem actualTransfer (i k l:ℕ) (I:i≤3) (K:k≤4-i):
    transfer 7 i (2*(l+k)) (4-i) (2*l)=head₀ 7 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  cases i with
  | zero =>
    have T:=MellinOddKKFourthRadialChargeSevenAllWaves.actual 7 0 (l+k) k (by norm_num) (by norm_num [a₀]) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at T
    exact T
  | succ i =>
    rw [show 4-(i+1)=3-i by omega]
    have T:=MellinOddKKLowDepthPhysicalWaveTable.actual 7 (i+1)  (3-i) k l (by norm_num) (by omega) (by omega)
    norm_num only [Nat.cast_ofNat] at T
    have A:a₀ (7:ℚ)+((i+1:ℕ):ℚ)=(11/2:ℚ)+((i+1:ℕ):ℚ):=by norm_num [a₀]
    rw [A] at T
    exact T

#print axioms actualTransfer
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
