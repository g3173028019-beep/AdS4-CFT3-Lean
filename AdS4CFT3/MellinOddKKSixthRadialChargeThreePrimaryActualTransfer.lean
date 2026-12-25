import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
import AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
/-! Actual original complete physical transfers, p=3, depth=6. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKSixthRadialChargeThreeAllWaves.W
theorem actualTransfer (i k l:ℕ) (I:i≤5) (K:k≤6-i):
    transfer 3 i (2*(l+k)) (6-i) (2*l)=head₀ 3 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  cases i with
  | zero =>
    have T:=MellinOddKKSixthRadialChargeThreeAllWaves.actual 3 0 (l+k) k (by norm_num) (by norm_num [a₀]) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at T
    exact T
  | succ i =>
    rw [show 6-(i+1)=5-i by omega]
    have T:=MellinOddKKFifthRadialChargeFivePrimaryActual.actualTransfer i k l (by omega) (by omega)
    have A:a₀ (3:ℚ)+((i+1:ℕ):ℚ)=a₀ (5:ℚ)+i:=by unfold a₀;push_cast;ring
    exact MellinOddKKPhysicalTransferSameParameter.actual 3 (i+1) 5 i (l+k) (5-i) (2*l)
      (by norm_num) (by norm_num) (by omega) A (MellinOddKKFifthRadialChargeFivePrimaryData.wave (2*(l+k):ℕ) i k) T

#print axioms actualTransfer
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
