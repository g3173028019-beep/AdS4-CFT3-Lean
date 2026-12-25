import AdS4CFT3.MellinOddKKFifthRadialChargeThreeAllWaves
/-!
# Actual leading ancestor at its displaced spin in the inward-five shell

Keep the exact known physical W family, without importing the
large arithmetic residue table. This specializes the original
true all-even-spin wave (including clips) directly at
J=2(l+k), L=2l. No descendant data is recalculated.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open MellinOddKKChargeReadout (a₀ head₀)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFifthRadialChargeThreeAllWaves (W actual)
noncomputable section
attribute [local irreducible] transfer head₀ W

theorem leadingShift (k l:ℕ) (K:k≤5):
    transfer 3 0 (2*(l+k)) 5 (2*l)=head₀ 3 0 (2*(l+k))*W (2*(l+k):ℕ) k:=by
  have A:a₀ (3:ℚ)+(0:ℕ)=7/2:=by norm_num [a₀]
  have T:=actual 3 0 (l+k) k (by norm_num) A K (by omega)
  rw [Nat.add_sub_cancel] at T
  exact T

#print axioms leadingShift
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
