import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 10. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

theorem raw10 (J:ℚ):term10 J=rawNum10 J/rawDen10 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 4) (older (J+2*4) 0) (wave (J+2*4) 0 4)
    (S4Num J) (S4Den J) (old0Num (J+2*4)) (old0Den (J+2*4))
    (w04Num (J+2*4)) (w04Den (J+2*4)) (S4_exact J) (old0Eq (J+2*4)) (w04Eq (J+2*4))

theorem reduced10 {J:ℚ} (H:0≤J):term10 J=num10 J/den10 J:=by
  rw [raw10]
  have N:rawNum10 J=num10 J*cancel10 J:=by
    unfold rawNum10 num10 cancel10 S4Num w04Num old0Num spin0Num spin1Num spin2Num spin3Num
    ring
  have D:rawDen10 J=den10 J*cancel10 J:=by
    unfold rawDen10 den10 cancel10 w04Den old0Den S4Den spin0Den spin1Den spin2Den spin3Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
