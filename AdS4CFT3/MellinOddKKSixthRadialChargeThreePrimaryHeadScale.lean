import AdS4CFT3.MellinOddKKAllDepthRelativePrimary
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-!
# Original absolute Ward head normalization at charge 3, inward 6

This is the unchanged independent geometric normalization identity
from the original actual primary proof; it requires no evaluation
of the signed residual and no tree primary gain assumption.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
open MellinOddKKChargeReadout (spectrum head₀ a₀)
open MellinOddKKSixthRadialChargeThreePrimaryData (gain headRatio)
noncomputable section

-- The all-depth physical head factorization already cancels the growing
-- spin-length ladders. Verify just the explicit short Ward ratio here.
attribute [local irreducible] head₀

theorem heads (J:ℕ):head₀ 3 6 J=head₀ 3 0 J*headRatio J:=by
  have E:MellinOddKKAllDepthRelativePrimary.headRatio (3:ℚ) 6 J=headRatio J:=by
    unfold MellinOddKKAllDepthRelativePrimary.headRatio MellinOddKKChargeReadout.ward₀
      MellinOddKKSixthRadialChargeThreePrimaryData.headRatio
    norm_num
    field_simp (disch:=positivity) <;> ring
  exact (MellinOddKKAllDepthRelativePrimary.heads (by norm_num:1<(3:ℚ)) 6 J).trans
    (congrArg (fun x:ℚ=>head₀ 3 0 J*x) E)

#print axioms heads
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryGain
