import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 13. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
open MellinOddKKFourthRadialChargeSevenPrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem raw13 (J:ℚ):term13 J=rawNum13 J/rawDen13 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 3) (older (J+2*3) 1) (wave (J+2*3) 1 3)
    (S3Num J) (S3Den J) (old1Num (J+2*3)) (old1Den (J+2*3))
    (w13Num (J+2*3)) (w13Den (J+2*3)) (S3_exact J) (old1Eq (J+2*3)) (w13Eq (J+2*3))

theorem reduced13 {J:ℚ} (H:0≤J):term13 J=num13 J/den13 J:=by
  rw [raw13]
  have N:rawNum13 J=num13 J*cancel13 J:=by
    unfold rawNum13 num13 cancel13 old1Num w13Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen13 J=den13 J*cancel13 J:=by
    unfold rawDen13 den13 cancel13 S3Den w13Den old1Den spin0Den spin1Den spin2Den
    ring
  have C:cancel13 J≠0:=by unfold cancel13;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear13 {J:ℚ} (H:0≤J):den J*term13 J=num13 J*factor13 J:=by
  rw [reduced13 H]
  have E:den J=den13 J*factor13 J:=by unfold den den13 factor13;ring
  have P:0<den13 J:=by unfold den13;positivity
  rw [E]
  calc
    _=factor13 J*((num13 J/den13 J)*den13 J):=by ring
    _=num13 J*factor13 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear13
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
