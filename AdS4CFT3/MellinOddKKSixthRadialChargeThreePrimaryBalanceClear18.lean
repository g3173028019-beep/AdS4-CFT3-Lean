import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 18. -/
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

theorem raw18 (J:ℚ):term18 J=rawNum18 J/rawDen18 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 4) (older (J+2*4) 1) (wave (J+2*4) 1 4)
    (S4Num J) (S4Den J) (old1Num (J+2*4)) (old1Den (J+2*4))
    (w14Num (J+2*4)) (w14Den (J+2*4)) (S4_exact J) (old1Eq (J+2*4)) (w14Eq (J+2*4))

theorem reduced18 {J:ℚ} (H:0≤J):term18 J=num18 J/den18 J:=by
  rw [raw18]
  have N:rawNum18 J=num18 J*cancel18 J:=by
    unfold rawNum18 num18 cancel18 old1Num S4Num w14Num spin0Num spin1Num spin2Num spin3Num
    ring
  have D:rawDen18 J=den18 J*cancel18 J:=by
    unfold rawDen18 den18 cancel18 w14Den S4Den old1Den spin0Den spin1Den spin2Den spin3Den
    ring
  have C:cancel18 J≠0:=by unfold cancel18;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear18 {J:ℚ} (H:0≤J):den J*term18 J=num18 J*factor18 J:=by
  rw [reduced18 H]
  have E:den J=den18 J*factor18 J:=by unfold den den18 factor18;ring
  have P:0<den18 J:=by unfold den18;positivity
  rw [E]
  calc
    _=factor18 J*((num18 J/den18 J)*den18 J):=by ring
    _=num18 J*factor18 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear18
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
