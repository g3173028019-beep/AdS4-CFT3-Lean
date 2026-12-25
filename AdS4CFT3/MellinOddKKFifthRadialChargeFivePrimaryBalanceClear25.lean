import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 25. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
open MellinOddKKFifthRadialChargeFivePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

theorem raw25 (J:ℚ):term25 J=rawNum25 J/rawDen25 J:=by
  unfold term25 ancestor rawNum25 rawDen25
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 1) (older (J+2*1) 4) (wave (J+2*1) 4 1)
    (S1Num J) (S1Den J) (old4Num (J+2*1)) (old4Den (J+2*1))
    (w41Num (J+2*1)) (w41Den (J+2*1)) (S1_exact J) (old4Eq (J+2*1)) (w41Eq (J+2*1))

theorem reduced25 {J:ℚ} (H:0≤J):term25 J=num25 J/den25 J:=by
  rw [raw25]
  have N:rawNum25 J=num25 J*cancel25 J:=by
    unfold rawNum25 num25 cancel25 w41Num S1Num old4Num spin0Num
    ring
  have D:rawDen25 J=den25 J*cancel25 J:=by
    unfold rawDen25 den25 cancel25 old4Den S1Den w41Den spin0Den
    ring
  have C:cancel25 J≠0:=by unfold cancel25;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear25 {J:ℚ} (H:0≤J):den J*term25 J=num25 J*factor25 J:=by
  rw [reduced25 H]
  have E:den J=den25 J*factor25 J:=by unfold den den25 factor25;ring
  have P:0<den25 J:=by unfold den25;positivity
  rw [E]
  calc
    _=factor25 J*((num25 J/den25 J)*den25 J):=by ring
    _=num25 J*factor25 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear25
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
