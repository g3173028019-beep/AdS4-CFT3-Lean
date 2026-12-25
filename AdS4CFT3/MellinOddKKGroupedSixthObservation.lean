import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-! Factor the original sixth-depth marked column independently of the inner beta index. -/
namespace AdS4CFT3.MellinOddKKGroupedMarkedObservation
open Finset
open MellinOddKKCompositionQuadrature (poch)
noncomputable section

theorem sixth (A:ℚ) (J r x:ℕ):
    MellinOddKKSixthRadialAngularForm.form A J r x=
      ∑j∈range (13-2*r),MellinOddKKSixthRadialAngularForm.closedCoeff A J r j*inner A J 6 r x j:=by
  unfold MellinOddKKSixthRadialAngularForm.form inner
  dsimp only
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  norm_num only [Nat.cast_ofNat]
  ring

#print axioms sixth
end
end AdS4CFT3.MellinOddKKGroupedMarkedObservation
