import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 17. -/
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

theorem raw17 (J:ℚ):term17 J=rawNum17 J/rawDen17 J:=by
  unfold term17 ancestor rawNum17 rawDen17
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 0) (older (J+2*0) 2) (wave (J+2*0) 2 0)
    (S0Num J) (S0Den J) (old2Num (J+2*0)) (old2Den (J+2*0))
    (w20Num (J+2*0)) (w20Den (J+2*0)) (S0_exact J) (old2Eq (J+2*0)) (w20Eq (J+2*0))

theorem reduced17 {J:ℚ} (H:0≤J):term17 J=num17 J/den17 J:=by
  rw [raw17]
  have N:rawNum17 J=num17 J*cancel17 J:=by
    unfold rawNum17 num17 cancel17 w20Num old2Num S0Num
    ring
  have D:rawDen17 J=den17 J*cancel17 J:=by
    unfold rawDen17 den17 cancel17 w20Den old2Den S0Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
