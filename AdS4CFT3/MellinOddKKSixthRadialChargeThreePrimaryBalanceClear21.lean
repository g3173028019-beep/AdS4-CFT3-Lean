import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 21. -/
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

theorem raw21 (J:ℚ):term21 J=rawNum21 J/rawDen21 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 2) (wave (J+2*1) 2 1)
    (S1Num J) (S1Den J) (old2Num (J+2*1)) (old2Den (J+2*1))
    (w21Num (J+2*1)) (w21Den (J+2*1)) (S1_exact J) (old2Eq (J+2*1)) (w21Eq (J+2*1))

theorem reduced21 {J:ℚ} (H:0≤J):term21 J=num21 J/den21 J:=by
  rw [raw21]
  have N:rawNum21 J=num21 J*cancel21 J:=by
    unfold rawNum21 num21 cancel21 old2Num S1Num w21Num spin0Num
    ring
  have D:rawDen21 J=den21 J*cancel21 J:=by
    unfold rawDen21 den21 cancel21 old2Den S1Den w21Den spin0Den
    ring
  have C:cancel21 J≠0:=by unfold cancel21;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear21 {J:ℚ} (H:0≤J):den J*term21 J=num21 J*factor21 J:=by
  rw [reduced21 H]
  have E:den J=den21 J*factor21 J:=by unfold den den21 factor21;ring
  have P:0<den21 J:=by unfold den21;positivity
  rw [E]
  calc
    _=factor21 J*((num21 J/den21 J)*den21 J):=by ring
    _=num21 J*factor21 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear21
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
