import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 21. -/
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

theorem raw21 (J:ℚ):term21 J=rawNum21 J/rawDen21 J:=by
  unfold term21 ancestor rawNum21 rawDen21
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 0) (older (J+2*0) 3) (wave (J+2*0) 3 0)
    (S0Num J) (S0Den J) (old3Num (J+2*0)) (old3Den (J+2*0))
    (w30Num (J+2*0)) (w30Den (J+2*0)) (S0_exact J) (old3Eq (J+2*0)) (w30Eq (J+2*0))

theorem reduced21 {J:ℚ} (H:0≤J):term21 J=num21 J/den21 J:=by
  rw [raw21]
  have N:rawNum21 J=num21 J*cancel21 J:=by
    unfold rawNum21 num21 cancel21 old3Num w30Num S0Num
    ring
  have D:rawDen21 J=den21 J*cancel21 J:=by
    unfold rawDen21 den21 cancel21 w30Den S0Den old3Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
