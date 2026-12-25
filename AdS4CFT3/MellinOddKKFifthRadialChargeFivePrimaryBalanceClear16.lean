import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 16. -/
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

theorem raw16 (J:ℚ):term16 J=rawNum16 J/rawDen16 J:=by
  unfold term16 ancestor rawNum16 rawDen16
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 4) (older (J+2*4) 1) (wave (J+2*4) 1 4)
    (S4Num J) (S4Den J) (old1Num (J+2*4)) (old1Den (J+2*4))
    (w14Num (J+2*4)) (w14Den (J+2*4)) (S4_exact J) (old1Eq (J+2*4)) (w14Eq (J+2*4))

theorem reduced16 {J:ℚ} (H:0≤J):term16 J=num16 J/den16 J:=by
  rw [raw16]
  have N:rawNum16 J=num16 J*cancel16 J:=by
    unfold rawNum16 num16 cancel16 old1Num S4Num w14Num spin0Num spin1Num spin2Num spin3Num
    ring
  have D:rawDen16 J=den16 J*cancel16 J:=by
    unfold rawDen16 den16 cancel16 w14Den S4Den old1Den spin0Den spin1Den spin2Den spin3Den
    ring
  have C:cancel16 J≠0:=by unfold cancel16;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear16 {J:ℚ} (H:0≤J):den J*term16 J=num16 J*factor16 J:=by
  rw [reduced16 H]
  have E:den J=den16 J*factor16 J:=by unfold den den16 factor16;ring
  have P:0<den16 J:=by unfold den16;positivity
  rw [E]
  calc
    _=factor16 J*((num16 J/den16 J)*den16 J):=by ring
    _=num16 J*factor16 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear16
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
