import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalance
/-!
# Actual absolute tree primary at charge 5, inward 4

All true bare poles and independently calculated prior descendants
are subtracted. The resulting rational coefficient is converted
to the leading normalization using the original Ward head.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryGain
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKFourthRadialChargeFivePrimaryData (gain headRatio)
noncomputable section

theorem heads (J:ℕ):head₀ 5 4 J=head₀ 5 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*4+J=J+8 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem actual (l:ℕ):spectrum 5 4 l=spectrum 5 0 l*gain (2*l:ℕ):=by
  rw [MellinOddKKFourthRadialChargeFivePrimaryActual.actualResidual,MellinOddKKFourthRadialChargeFivePrimaryBalance.balance (by positivity:0≤((2*l:ℕ):ℚ))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(5:ℚ)) 4 (2*l)).ne').2
  have E:=MellinOddKKSecondRadialActualAncestors.leadingHead 5 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat] at E
  rw [←E,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryGain
