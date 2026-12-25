import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 23. -/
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

theorem raw23 (J:ℚ):term23 J=rawNum23 J/rawDen23 J:=by
  unfold term23 ancestor rawNum23 rawDen23
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 2) (older (J+2*2) 3) (wave (J+2*2) 3 2)
    (S2Num J) (S2Den J) (old3Num (J+2*2)) (old3Den (J+2*2))
    (w32Num (J+2*2)) (w32Den (J+2*2)) (S2_exact J) (old3Eq (J+2*2)) (w32Eq (J+2*2))

theorem reduced23 {J:ℚ} (H:0≤J):term23 J=num23 J/den23 J:=by
  rw [raw23]
  have N:rawNum23 J=num23 J*cancel23 J:=by
    unfold rawNum23 num23 cancel23 old3Num w32Num S2Num spin0Num spin1Num
    ring
  have D:rawDen23 J=den23 J*cancel23 J:=by
    unfold rawDen23 den23 cancel23 w32Den S2Den old3Den spin0Den spin1Den
    ring
  have C:cancel23 J≠0:=by unfold cancel23;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear23 {J:ℚ} (H:0≤J):den J*term23 J=num23 J*factor23 J:=by
  rw [reduced23 H]
  have E:den J=den23 J*factor23 J:=by unfold den den23 factor23;ring
  have P:0<den23 J:=by unfold den23;positivity
  rw [E]
  calc
    _=factor23 J*((num23 J/den23 J)*den23 J):=by ring
    _=num23 J*factor23 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear23
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
