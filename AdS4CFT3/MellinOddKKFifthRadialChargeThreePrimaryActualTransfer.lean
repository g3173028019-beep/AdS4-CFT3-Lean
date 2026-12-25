import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualLeadingShift
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualLowerShift
/-!
# Actual physical transfer for every ancestor of the charge-3 inward-five shell

The original leading wave is transported at displaced spin by
LeadingShift, and all remaining physical waves by LowerShift at
the exact same absolute A and depth as the verified p5 ancestors.
This single attachment covers the full finite ancestor support,
with no additional Ward numerical computation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open MellinOddKKChargeReadout (head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFifthRadialChargeThreePrimaryData (wave)
noncomputable section
attribute [local irreducible] transfer head₀ MellinOddKKFourthRadialChargeFivePrimaryData.wave MellinOddKKFifthRadialChargeThreeAllWaves.W

theorem actualTransfer (i k l:ℕ) (I:i≤4) (K:k≤5-i):
    transfer 3 i (2*(l+k)) (5-i) (2*l)=head₀ 3 i (2*(l+k))*wave (2*(l+k):ℕ) i k:=by
  cases i with
  | zero => exact leadingShift k l (by omega)
  | succ i =>
    rw [show 5-(i+1)=4-i by omega]
    exact lowerShift i k l (by omega) (by omega)

#print axioms actualTransfer
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
