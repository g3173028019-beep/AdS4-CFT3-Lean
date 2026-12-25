import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalance
/-!
# Actual absolute tree primary at charge 3, inward 5

All true bare poles and independently calculated prior descendants
are subtracted. The resulting rational coefficient is converted
to the leading normalization using the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryGain
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKFifthRadialChargeThreePrimaryData (gain headRatio)
noncomputable section

theorem heads (J:ℕ):head₀ 3 5 J=head₀ 3 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*5+J=J+10 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem actual (l:ℕ):spectrum 3 5 l=spectrum 3 0 l*gain (2*l:ℕ):=by
  rw [MellinOddKKFifthRadialChargeThreePrimaryActual.actualResidual,MellinOddKKFifthRadialChargeThreePrimaryBalance.balance (by positivity:0≤((2*l:ℕ):ℚ))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 5 (2*l)).ne').2
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat] at E
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryGain
