import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-! Exact already proved earlier absolute head at charge 3, radial 4. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

-- Only exact already established previous physical head identities are
-- needed; do not reduce their large definitions inside local rewriting.
attribute [local irreducible] spectrum head₀ weight
attribute [local irreducible] MellinOddKKFourthRadialChargeThreePrimaryData.gain
attribute [local irreducible] MellinOddKKFourthRadialChargeThreePrimaryData.headRatio
attribute [local irreducible] MellinOddKKSixthRadialChargeThreePrimaryData.older

theorem oldHead4 (l:ℕ):
    spectrum 3 4 l*head₀ 3 4 (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) 4:=by
  have L:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat,show ((3:ℚ)+4)/2=7/2 by norm_num] at L
  rw [MellinOddKKFourthRadialChargeThreePrimaryGain.actual,
    MellinOddKKFourthRadialChargeThreePrimaryGain.heads,←L]
  simp only [older]
  ac_rfl

#print axioms oldHead4
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
