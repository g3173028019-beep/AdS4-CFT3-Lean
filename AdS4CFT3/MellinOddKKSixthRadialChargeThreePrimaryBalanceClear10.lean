import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 10. -/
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

theorem raw10 (J:ℚ):term10 J=rawNum10 J/rawDen10 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 3) (older (J+2*3) 0) (wave (J+2*3) 0 3)
    (S3Num J) (S3Den J) (old0Num (J+2*3)) (old0Den (J+2*3))
    (w03Num (J+2*3)) (w03Den (J+2*3)) (S3_exact J) (old0Eq (J+2*3)) (w03Eq (J+2*3))

theorem reduced10 {J:ℚ} (H:0≤J):term10 J=num10 J/den10 J:=by
  rw [raw10]
  have N:rawNum10 J=num10 J*cancel10 J:=by
    unfold rawNum10 num10 cancel10 old0Num w03Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen10 J=den10 J*cancel10 J:=by
    unfold rawDen10 den10 cancel10 w03Den S3Den old0Den spin0Den spin1Den spin2Den
    ring
  have C:cancel10 J≠0:=by unfold cancel10;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear10 {J:ℚ} (H:0≤J):den J*term10 J=num10 J*factor10 J:=by
  rw [reduced10 H]
  have E:den J=den10 J*factor10 J:=by unfold den den10 factor10;ring
  have P:0<den10 J:=by unfold den10;positivity
  rw [E]
  calc
    _=factor10 J*((num10 J/den10 J)*den10 J):=by ring
    _=num10 J*factor10 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear10
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
