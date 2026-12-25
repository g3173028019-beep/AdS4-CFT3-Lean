import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 17. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
open MellinOddKKSixthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

theorem raw17 (J:ℚ):term17 J=rawNum17 J/rawDen17 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 3) (older (J+2*3) 1) (wave (J+2*3) 1 3)
    (S3Num J) (S3Den J) (old1Num (J+2*3)) (old1Den (J+2*3))
    (w13Num (J+2*3)) (w13Den (J+2*3)) (S3_exact J) (old1Eq (J+2*3)) (w13Eq (J+2*3))

theorem reduced17 {J:ℚ} (H:0≤J):term17 J=num17 J/den17 J:=by
  rw [raw17]
  have N:rawNum17 J=num17 J*cancel17 J:=by
    unfold rawNum17 num17 cancel17 old1Num w13Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen17 J=den17 J*cancel17 J:=by
    unfold rawDen17 den17 cancel17 S3Den w13Den old1Den spin0Den spin1Den spin2Den
    ring
  have C:cancel17 J≠0:=by unfold cancel17;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear17 {J:ℚ} (H:0≤J):den J*term17 J=num17 J*factor17 J:=by
  rw [reduced17 H]
  have E:den J=den17 J*factor17 J:=by unfold den den17 factor17;ring
  have P:0<den17 J:=by unfold den17;positivity
  rw [E]
  calc
    _=factor17 J*((num17 J/den17 J)*den17 J):=by ring
    _=num17 J*factor17 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear17
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
