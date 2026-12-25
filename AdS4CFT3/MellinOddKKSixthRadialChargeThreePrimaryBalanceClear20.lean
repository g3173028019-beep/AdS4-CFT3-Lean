import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 20. -/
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

theorem raw20 (J:ℚ):term20 J=rawNum20 J/rawDen20 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 0) (older (J+2*0) 2) (wave (J+2*0) 2 0)
    (S0Num J) (S0Den J) (old2Num (J+2*0)) (old2Den (J+2*0))
    (w20Num (J+2*0)) (w20Den (J+2*0)) (S0_exact J) (old2Eq (J+2*0)) (w20Eq (J+2*0))

theorem reduced20 {J:ℚ} (H:0≤J):term20 J=num20 J/den20 J:=by
  rw [raw20]
  have N:rawNum20 J=num20 J*cancel20 J:=by
    unfold rawNum20 num20 cancel20 w20Num old2Num S0Num
    ring
  have D:rawDen20 J=den20 J*cancel20 J:=by
    unfold rawDen20 den20 cancel20 w20Den old2Den S0Den
    ring
  have C:cancel20 J≠0:=by unfold cancel20;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear20 {J:ℚ} (H:0≤J):den J*term20 J=num20 J*factor20 J:=by
  rw [reduced20 H]
  have E:den J=den20 J*factor20 J:=by unfold den den20 factor20;ring
  have P:0<den20 J:=by unfold den20;positivity
  rw [E]
  calc
    _=factor20 J*((num20 J/den20 J)*den20 J):=by ring
    _=num20 J*factor20 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear20
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
