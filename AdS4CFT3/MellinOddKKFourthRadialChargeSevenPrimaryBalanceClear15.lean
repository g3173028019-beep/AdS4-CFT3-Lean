import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 15. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
open MellinOddKKFourthRadialChargeSevenPrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 1) (older (J+2*1) 2) (wave (J+2*1) 2 1)
    (S1Num J) (S1Den J) (old2Num (J+2*1)) (old2Den (J+2*1))
    (w21Num (J+2*1)) (w21Den (J+2*1)) (S1_exact J) (old2Eq (J+2*1)) (w21Eq (J+2*1))

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:rawNum15 J=num15 J*cancel15 J:=by
    unfold rawNum15 num15 cancel15 old2Num S1Num w21Num spin0Num
    ring
  have D:rawDen15 J=den15 J*cancel15 J:=by
    unfold rawDen15 den15 cancel15 old2Den S1Den w21Den spin0Den
    ring
  have C:cancel15 J≠0:=by unfold cancel15;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear15 {J:ℚ} (H:0≤J):den J*term15 J=num15 J*factor15 J:=by
  rw [reduced15 H]
  have E:den J=den15 J*factor15 J:=by unfold den den15 factor15;ring
  have P:0<den15 J:=by unfold den15;positivity
  rw [E]
  calc
    _=factor15 J*((num15 J/den15 J)*den15 J):=by ring
    _=num15 J*factor15 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear15
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
