import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 23. -/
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

theorem raw23 (J:ℚ):term23 J=rawNum23 J/rawDen23 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 3) (older (J+2*3) 2) (wave (J+2*3) 2 3)
    (S3Num J) (S3Den J) (old2Num (J+2*3)) (old2Den (J+2*3))
    (w23Num (J+2*3)) (w23Den (J+2*3)) (S3_exact J) (old2Eq (J+2*3)) (w23Eq (J+2*3))

theorem reduced23 {J:ℚ} (H:0≤J):term23 J=num23 J/den23 J:=by
  rw [raw23]
  have N:rawNum23 J=num23 J*cancel23 J:=by
    unfold rawNum23 num23 cancel23 w23Num old2Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen23 J=den23 J*cancel23 J:=by
    unfold rawDen23 den23 cancel23 w23Den old2Den S3Den spin0Den spin1Den spin2Den
    ring
  have C:cancel23 J≠0:=by unfold cancel23;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear23 {J:ℚ} (H:0≤J):den J*term23 J=num23 J*factor23 J:=by
  rw [reduced23 H]
  have E:den J=den23 J*factor23 J:=by unfold den den23 factor23;ring
  have P:0<den23 J:=by unfold den23;positivity
  rw [E]
  calc
    _=factor23 J*((num23 J/den23 J)*den23 J):=by ring
    _=num23 J*factor23 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear23
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
