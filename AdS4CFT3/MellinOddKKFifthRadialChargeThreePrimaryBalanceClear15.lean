import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 15. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 3) (older (J+2*3) 1) (wave (J+2*3) 1 3)
    (S3Num J) (S3Den J) (old1Num (J+2*3)) (old1Den (J+2*3))
    (w13Num (J+2*3)) (w13Den (J+2*3)) (S3_exact J) (old1Eq (J+2*3)) (w13Eq (J+2*3))

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:rawNum15 J=num15 J*cancel15 J:=by
    unfold rawNum15 num15 cancel15 old1Num w13Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen15 J=den15 J*cancel15 J:=by
    unfold rawDen15 den15 cancel15 w13Den old1Den S3Den spin0Den spin1Den spin2Den
    ring
  have C:cancel15 J≠0:=by unfold cancel15;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear15 {J:ℚ} (H:0≤J):den J*term15 J=num15 J*factor15 J:=by
  rw [reduced15 H]
  have E:den J=den15 J*factor15 J:=by unfold den den15 factor15;ring
  have P:0<den15 J:=by unfold den15;positivity
  rw [E]
  calc
    _=factor15 J*((num15 J/den15 J)*den15 J):=by ring
    _=num15 J*factor15 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear15
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
