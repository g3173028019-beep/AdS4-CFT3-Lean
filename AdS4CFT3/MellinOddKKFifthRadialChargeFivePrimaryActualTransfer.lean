import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
import AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
/-! Actual original complete physical transfers, p=5, depth=5. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKFifthRadialChargeFiveAllWaves.W
theorem actualTransfer (i k l:ℕ) (I:i≤4) (K:k≤5-i):
    transfer 5 i (2*(l+k)) (5-i) (2*l)=head₀ 5 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  cases i with
  | zero =>
    have T:=MellinOddKKFifthRadialChargeFiveAllWaves.actual 5 0 (l+k) k (by norm_num) (by norm_num [a₀]) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at T
    exact T
  | succ i =>
    rw [show 5-(i+1)=4-i by omega]
    have T:=MellinOddKKFourthRadialChargeSevenPrimaryActual.actualTransfer i k l (by omega) (by omega)
    have A:a₀ (5:ℚ)+((i+1:ℕ):ℚ)=a₀ (7:ℚ)+i:=by unfold a₀;push_cast;ring
    exact MellinOddKKPhysicalTransferSameParameter.actual 5 (i+1) 7 i (l+k) (4-i) (2*l)
      (by norm_num) (by norm_num) (by omega) A (MellinOddKKFourthRadialChargeSevenPrimaryData.wave (2*(l+k):ℕ) i k) T

#print axioms actualTransfer
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
