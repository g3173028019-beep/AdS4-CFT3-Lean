import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 29. -/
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

theorem raw29 (J:ℚ):term29 J=rawNum29 J/rawDen29 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 0) (older (J+2*0) 4) (wave (J+2*0) 4 0)
    (S0Num J) (S0Den J) (old4Num (J+2*0)) (old4Den (J+2*0))
    (w40Num (J+2*0)) (w40Den (J+2*0)) (S0_exact J) (old4Eq (J+2*0)) (w40Eq (J+2*0))

theorem reduced29 {J:ℚ} (H:0≤J):term29 J=num29 J/den29 J:=by
  rw [raw29]
  have N:rawNum29 J=num29 J*cancel29 J:=by
    unfold rawNum29 num29 cancel29 w40Num old4Num S0Num
    ring
  have D:rawDen29 J=den29 J*cancel29 J:=by
    unfold rawDen29 den29 cancel29 old4Den w40Den S0Den
    ring
  have C:cancel29 J≠0:=by unfold cancel29;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear29 {J:ℚ} (H:0≤J):den J*term29 J=num29 J*factor29 J:=by
  rw [reduced29 H]
  have E:den J=den29 J*factor29 J:=by unfold den den29 factor29;ring
  have P:0<den29 J:=by unfold den29;positivity
  rw [E]
  calc
    _=factor29 J*((num29 J/den29 J)*den29 J):=by ring
    _=num29 J*factor29 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear29
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
