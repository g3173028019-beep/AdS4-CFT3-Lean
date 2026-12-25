import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 17. -/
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

theorem raw17 (J:ℚ):term17 J=rawNum17 J/rawDen17 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 0) (older (J+2*0) 3) (wave (J+2*0) 3 0)
    (S0Num J) (S0Den J) (old3Num (J+2*0)) (old3Den (J+2*0))
    (w30Num (J+2*0)) (w30Den (J+2*0)) (S0_exact J) (old3Eq (J+2*0)) (w30Eq (J+2*0))

theorem reduced17 {J:ℚ} (H:0≤J):term17 J=num17 J/den17 J:=by
  rw [raw17]
  have N:rawNum17 J=num17 J*cancel17 J:=by
    unfold rawNum17 num17 cancel17 old3Num w30Num S0Num
    ring
  have D:rawDen17 J=den17 J*cancel17 J:=by
    unfold rawDen17 den17 cancel17 w30Den S0Den old3Den
    ring
  have C:cancel17 J≠0:=by unfold cancel17;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear17 {J:ℚ} (H:0≤J):den J*term17 J=num17 J*factor17 J:=by
  rw [reduced17 H]
  have E:den J=den17 J*factor17 J:=by unfold den den17 factor17;ring
  have P:0<den17 J:=by unfold den17;positivity
  rw [E]
  calc
    _=factor17 J*((num17 J/den17 J)*den17 J):=by ring
    _=num17 J*factor17 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear17
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
