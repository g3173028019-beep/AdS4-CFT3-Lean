import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 18. -/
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

theorem raw18 (J:ℚ):term18 J=rawNum18 J/rawDen18 J:=by
  unfold term18 ancestor rawNum18 rawDen18
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 1) (older (J+2*1) 2) (wave (J+2*1) 2 1)
    (S1Num J) (S1Den J) (old2Num (J+2*1)) (old2Den (J+2*1))
    (w21Num (J+2*1)) (w21Den (J+2*1)) (S1_exact J) (old2Eq (J+2*1)) (w21Eq (J+2*1))

theorem reduced18 {J:ℚ} (H:0≤J):term18 J=num18 J/den18 J:=by
  rw [raw18]
  have N:rawNum18 J=num18 J*cancel18 J:=by
    unfold rawNum18 num18 cancel18 old2Num S1Num w21Num spin0Num
    ring
  have D:rawDen18 J=den18 J*cancel18 J:=by
    unfold rawDen18 den18 cancel18 old2Den S1Den w21Den spin0Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
