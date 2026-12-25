import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 12. -/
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

theorem raw12 (J:ℚ):term12 J=rawNum12 J/rawDen12 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 2) (older (J+2*2) 1) (wave (J+2*2) 1 2)
    (S2Num J) (S2Den J) (old1Num (J+2*2)) (old1Den (J+2*2))
    (w12Num (J+2*2)) (w12Den (J+2*2)) (S2_exact J) (old1Eq (J+2*2)) (w12Eq (J+2*2))

theorem reduced12 {J:ℚ} (H:0≤J):term12 J=num12 J/den12 J:=by
  rw [raw12]
  have N:rawNum12 J=num12 J*cancel12 J:=by
    unfold rawNum12 num12 cancel12 w12Num old1Num S2Num spin0Num spin1Num
    ring
  have D:rawDen12 J=den12 J*cancel12 J:=by
    unfold rawDen12 den12 cancel12 w12Den S2Den old1Den spin0Den spin1Den
    ring
  have C:cancel12 J≠0:=by unfold cancel12;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear12 {J:ℚ} (H:0≤J):den J*term12 J=num12 J*factor12 J:=by
  rw [reduced12 H]
  have E:den J=den12 J*factor12 J:=by unfold den den12 factor12;ring
  have P:0<den12 J:=by unfold den12;positivity
  rw [E]
  calc
    _=factor12 J*((num12 J/den12 J)*den12 J):=by ring
    _=num12 J*factor12 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear12
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
