import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 30. -/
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

theorem raw30 (J:ℚ):term30 J=rawNum30 J/rawDen30 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 4) (wave (J+2*1) 4 1)
    (S1Num J) (S1Den J) (old4Num (J+2*1)) (old4Den (J+2*1))
    (w41Num (J+2*1)) (w41Den (J+2*1)) (S1_exact J) (old4Eq (J+2*1)) (w41Eq (J+2*1))

theorem reduced30 {J:ℚ} (H:0≤J):term30 J=num30 J/den30 J:=by
  rw [raw30]
  have N:rawNum30 J=num30 J*cancel30 J:=by
    unfold rawNum30 num30 cancel30 w41Num S1Num old4Num spin0Num
    ring
  have D:rawDen30 J=den30 J*cancel30 J:=by
    unfold rawDen30 den30 cancel30 old4Den S1Den w41Den spin0Den
    ring
  have C:cancel30 J≠0:=by unfold cancel30;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear30 {J:ℚ} (H:0≤J):den J*term30 J=num30 J*factor30 J:=by
  rw [reduced30 H]
  have E:den J=den30 J*factor30 J:=by unfold den den30 factor30;ring
  have P:0<den30 J:=by unfold den30;positivity
  rw [E]
  calc
    _=factor30 J*((num30 J/den30 J)*den30 J):=by ring
    _=num30 J*factor30 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear30
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
