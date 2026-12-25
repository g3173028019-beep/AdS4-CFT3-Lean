import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryHeadScale
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalance
/-!
# Actual absolute tree primary at charge 3, inward 6

All true bare poles and independently calculated prior descendants
are subtracted. The resulting rational coefficient is converted
to the leading normalization using the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKSixthRadialChargeThreePrimaryData (gain headRatio)
noncomputable section

theorem actual (l:ℕ):spectrum 3 6 l=spectrum 3 0 l*gain (2*l:ℕ):=by
  rw [MellinOddKKSixthRadialChargeThreePrimaryActual.actualResidual,MellinOddKKSixthRadialChargeThreePrimaryBalance.balance (by positivity:0≤((2*l:ℕ):ℚ))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 6 (2*l)).ne').2
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat] at E
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
