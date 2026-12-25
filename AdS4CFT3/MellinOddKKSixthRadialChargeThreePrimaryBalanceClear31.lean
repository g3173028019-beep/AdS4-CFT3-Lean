import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 31. -/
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

theorem raw31 (J:ℚ):term31 J=rawNum31 J/rawDen31 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 4) (wave (J+2*2) 4 2)
    (S2Num J) (S2Den J) (old4Num (J+2*2)) (old4Den (J+2*2))
    (w42Num (J+2*2)) (w42Den (J+2*2)) (S2_exact J) (old4Eq (J+2*2)) (w42Eq (J+2*2))

theorem reduced31 {J:ℚ} (H:0≤J):term31 J=num31 J/den31 J:=by
  rw [raw31]
  have N:rawNum31 J=num31 J*cancel31 J:=by
    unfold rawNum31 num31 cancel31 w42Num S2Num old4Num spin0Num spin1Num
    ring
  have D:rawDen31 J=den31 J*cancel31 J:=by
    unfold rawDen31 den31 cancel31 old4Den S2Den w42Den spin0Den spin1Den
    ring
  have C:cancel31 J≠0:=by unfold cancel31;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear31 {J:ℚ} (H:0≤J):den J*term31 J=num31 J*factor31 J:=by
  rw [reduced31 H]
  have E:den J=den31 J*factor31 J:=by unfold den den31 factor31;ring
  have P:0<den31 J:=by unfold den31;positivity
  rw [E]
  calc
    _=factor31 J*((num31 J/den31 J)*den31 J):=by ring
    _=num31 J*factor31 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear31
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
