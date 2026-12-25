import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 16. -/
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

theorem raw16 (J:ℚ):term16 J=rawNum16 J/rawDen16 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 2) (older (J+2*2) 2) (wave (J+2*2) 2 2)
    (S2Num J) (S2Den J) (old2Num (J+2*2)) (old2Den (J+2*2))
    (w22Num (J+2*2)) (w22Den (J+2*2)) (S2_exact J) (old2Eq (J+2*2)) (w22Eq (J+2*2))

theorem reduced16 {J:ℚ} (H:0≤J):term16 J=num16 J/den16 J:=by
  rw [raw16]
  have N:rawNum16 J=num16 J*cancel16 J:=by
    unfold rawNum16 num16 cancel16 S2Num old2Num w22Num spin0Num spin1Num
    ring
  have D:rawDen16 J=den16 J*cancel16 J:=by
    unfold rawDen16 den16 cancel16 S2Den old2Den w22Den spin0Den spin1Den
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
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
