import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-! The original actual transfer's leading ancestor case, using the
fully checked physical p3 sixth-depth Ward waves. No other tree
head, source or primary gain is a premise. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKSixthRadialChargeThreePrimaryData (wave)
noncomputable section

attribute [local irreducible] transfer head₀ MellinOddKKSixthRadialChargeThreeAllWaves.W wave

theorem actualTransfer_zero (k l:ℕ) (K:k≤6):
    transfer 3 0 (2*(l+k)) 6 (2*l)=head₀ 3 0 (2*(l+k))*wave (2*(l+k):ℕ) 0 k:=by
  have T:=MellinOddKKSixthRadialChargeThreeAllWaves.actual 3 0 (l+k) k
    (by norm_num) (by norm_num [a₀]) K (by omega)
  rw [Nat.add_sub_cancel] at T
  simpa only [wave] using T

-- The original actual dependencies have prior checked receipts.
-- Compile this new endpoint without a separate transitive axiom traversal.
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
