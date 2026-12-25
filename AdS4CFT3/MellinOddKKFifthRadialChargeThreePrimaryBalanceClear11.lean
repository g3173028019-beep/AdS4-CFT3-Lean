import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 11. -/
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

theorem raw11 (J:ℚ):term11 J=rawNum11 J/rawDen11 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 5) (older (J+2*5) 0) (wave (J+2*5) 0 5)
    (S5Num J) (S5Den J) (old0Num (J+2*5)) (old0Den (J+2*5))
    (w05Num (J+2*5)) (w05Den (J+2*5)) (S5_exact J) (old0Eq (J+2*5)) (w05Eq (J+2*5))

theorem reduced11 {J:ℚ} (H:0≤J):term11 J=num11 J/den11 J:=by
  rw [raw11]
  have N:rawNum11 J=num11 J*cancel11 J:=by
    unfold rawNum11 num11 cancel11 S5Num w05Num old0Num spin0Num spin1Num spin2Num spin3Num spin4Num
    ring
  have D:rawDen11 J=den11 J*cancel11 J:=by
    unfold rawDen11 den11 cancel11 w05Den old0Den S5Den spin0Den spin1Den spin2Den spin3Den spin4Den
    ring
  have C:cancel11 J≠0:=by unfold cancel11;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear11 {J:ℚ} (H:0≤J):den J*term11 J=num11 J*factor11 J:=by
  rw [reduced11 H]
  have E:den J=den11 J*factor11 J:=by unfold den den11 factor11;ring
  have P:0<den11 J:=by unfold den11;positivity
  rw [E]
  calc
    _=factor11 J*((num11 J/den11 J)*den11 J):=by ring
    _=num11 J*factor11 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear11
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
