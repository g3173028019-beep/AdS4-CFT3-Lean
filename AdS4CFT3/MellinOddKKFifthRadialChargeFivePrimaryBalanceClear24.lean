import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 24. -/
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

theorem raw24 (J:ℚ):term24 J=rawNum24 J/rawDen24 J:=by
  unfold term24 ancestor rawNum24 rawDen24
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 0) (older (J+2*0) 4) (wave (J+2*0) 4 0)
    (S0Num J) (S0Den J) (old4Num (J+2*0)) (old4Den (J+2*0))
    (w40Num (J+2*0)) (w40Den (J+2*0)) (S0_exact J) (old4Eq (J+2*0)) (w40Eq (J+2*0))

theorem reduced24 {J:ℚ} (H:0≤J):term24 J=num24 J/den24 J:=by
  rw [raw24]
  have N:rawNum24 J=num24 J*cancel24 J:=by
    unfold rawNum24 num24 cancel24 w40Num old4Num S0Num
    ring
  have D:rawDen24 J=den24 J*cancel24 J:=by
    unfold rawDen24 den24 cancel24 old4Den w40Den S0Den
    ring
  have C:cancel24 J≠0:=by unfold cancel24;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear24 {J:ℚ} (H:0≤J):den J*term24 J=num24 J*factor24 J:=by
  rw [reduced24 H]
  have E:den J=den24 J*factor24 J:=by unfold den den24 factor24;ring
  have P:0<den24 J:=by unfold den24;positivity
  rw [E]
  calc
    _=factor24 J*((num24 J/den24 J)*den24 J):=by ring
    _=num24 J*factor24 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear24
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
