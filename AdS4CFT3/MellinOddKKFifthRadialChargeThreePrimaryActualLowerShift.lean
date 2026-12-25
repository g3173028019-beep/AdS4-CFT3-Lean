import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
import AdS4CFT3.MellinOddKKPhysicalTransferSameParameter
/-!
# All four lower ancestor depths at the same absolute parameter

For p=3, i=i'+1 the actual A is identical to p'=5, i',
and depth 5−(i'+1)=4−i'. Transport the entire already
independently verified p5 physical theorem; the Ward heads retain
their original physical labels and their original normalization.
This single theorem covers every true lower transfer required
in the inward-five residue and all of their spin displacements.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeFivePrimaryData (wave)
open MellinOddKKPhysicalTransferSameParameter (actual)
noncomputable section
attribute [local irreducible] transfer head₀ wave

theorem lowerShift (i k l:ℕ) (I:i≤3) (H:k≤4-i):
    transfer 3 (i+1) (2*(l+k)) (4-i) (2*l)=head₀ 3 (i+1) (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  have A:a₀ (3:ℚ)+((i+1:ℕ):ℚ)=a₀ (5:ℚ)+i:=by
    unfold a₀
    push_cast
    ring
  exact actual 3 (i+1) 5 i (l+k) (4-i) (2*l) (by norm_num) (by norm_num) (by omega) A
    (wave (2*(l+k):ℕ) i k) (MellinOddKKFourthRadialChargeFivePrimaryActual.actualTransfer i k l I H)

#print axioms lowerShift
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
