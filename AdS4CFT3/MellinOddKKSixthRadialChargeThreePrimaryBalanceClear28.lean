import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 28. -/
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

theorem raw28 (J:ℚ):term28 J=rawNum28 J/rawDen28 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 3) (older (J+2*3) 3) (wave (J+2*3) 3 3)
    (S3Num J) (S3Den J) (old3Num (J+2*3)) (old3Den (J+2*3))
    (w33Num (J+2*3)) (w33Den (J+2*3)) (S3_exact J) (old3Eq (J+2*3)) (w33Eq (J+2*3))

theorem reduced28 {J:ℚ} (H:0≤J):term28 J=num28 J/den28 J:=by
  rw [raw28]
  have N:rawNum28 J=num28 J*cancel28 J:=by
    unfold rawNum28 num28 cancel28 old3Num S3Num w33Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen28 J=den28 J*cancel28 J:=by
    unfold rawDen28 den28 cancel28 w33Den S3Den old3Den spin0Den spin1Den spin2Den
    ring
  have C:cancel28 J≠0:=by unfold cancel28;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear28 {J:ℚ} (H:0≤J):den J*term28 J=num28 J*factor28 J:=by
  rw [reduced28 H]
  have E:den J=den28 J*factor28 J:=by unfold den den28 factor28;ring
  have P:0<den28 J:=by unfold den28;positivity
  rw [E]
  calc
    _=factor28 J*((num28 J/den28 J)*den28 J):=by ring
    _=num28 J*factor28 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear28
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
