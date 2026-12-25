import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 24. -/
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

theorem raw24 (J:ℚ):term24 J=rawNum24 J/rawDen24 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 4) (older (J+2*4) 2) (wave (J+2*4) 2 4)
    (S4Num J) (S4Den J) (old2Num (J+2*4)) (old2Den (J+2*4))
    (w24Num (J+2*4)) (w24Den (J+2*4)) (S4_exact J) (old2Eq (J+2*4)) (w24Eq (J+2*4))

theorem reduced24 {J:ℚ} (H:0≤J):term24 J=num24 J/den24 J:=by
  rw [raw24]
  have N:rawNum24 J=num24 J*cancel24 J:=by
    unfold rawNum24 num24 cancel24 old2Num w24Num S4Num spin0Num spin1Num spin2Num spin3Num
    ring
  have D:rawDen24 J=den24 J*cancel24 J:=by
    unfold rawDen24 den24 cancel24 w24Den old2Den S4Den spin0Den spin1Den spin2Den spin3Den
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
