import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryActual
import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalance
import AdS4CFT3.MellinOddRRAllOddPrimaryRecurrence
/-!
# Actual p3 fourth inward absolute tree primary

The five bare poles and fourteen true physical ancestors are
independently evaluated. Their exact rational difference is
converted through the original absolute Ward head, yielding
the physical all-even-spin tree coefficient for τ15 RR cut.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryGain
open MellinOddKKChargeReadout (spectrum head₀)
open MellinOddKKFourthRadialChargeThreePrimaryData (gain headRatio)
open MellinOddRRAllOddPrimaryRecurrence (absHead)
noncomputable section

theorem heads (J:ℕ):head₀ 3 4 J=head₀ 3 0 J*headRatio J:=by
  unfold head₀
  rw [show 2*4+J=J+8 by omega,pow_add]
  unfold MellinOddKKChargeReadout.ward₀ headRatio
  norm_num
  field_simp (disch:=positivity) <;> ring

theorem abs_heads (J:ℕ):absHead 4 J=absHead 0 J*headRatio J:=by
  unfold absHead
  rw [heads]
  ring

theorem actual (l:ℕ):spectrum 3 4 l=spectrum 3 0 l*gain (2*l:ℕ):=by
  rw [MellinOddKKFourthRadialChargeThreePrimaryActual.actualResidual,
    MellinOddKKFourthRadialChargeThreePrimaryBalance.balance (by positivity:0≤((2*l:ℕ):ℚ))]
  apply (div_eq_iff (MellinOddKKFiniteWardWindow.head_pos (by norm_num:1<(3:ℚ)) 4 (2*l)).ne').2
  rw [←MellinOddRRAllOddChargeThreeThirdActual.head0,heads]
  ring

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryGain
