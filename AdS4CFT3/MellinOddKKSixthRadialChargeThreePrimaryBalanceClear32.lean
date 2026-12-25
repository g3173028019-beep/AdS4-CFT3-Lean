import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 32. -/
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

theorem raw32 (J:ℚ):term32 J=rawNum32 J/rawDen32 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 0) (older (J+2*0) 5) (wave (J+2*0) 5 0)
    (S0Num J) (S0Den J) (old5Num (J+2*0)) (old5Den (J+2*0))
    (w50Num (J+2*0)) (w50Den (J+2*0)) (S0_exact J) (old5Eq (J+2*0)) (w50Eq (J+2*0))

theorem reduced32 {J:ℚ} (H:0≤J):term32 J=num32 J/den32 J:=by
  rw [raw32]
  have N:rawNum32 J=num32 J*cancel32 J:=by
    unfold rawNum32 num32 cancel32 w50Num S0Num old5Num
    ring
  have D:rawDen32 J=den32 J*cancel32 J:=by
    unfold rawDen32 den32 cancel32 w50Den S0Den old5Den
    ring
  have C:cancel32 J≠0:=by unfold cancel32;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear32 {J:ℚ} (H:0≤J):den J*term32 J=num32 J*factor32 J:=by
  rw [reduced32 H]
  have E:den J=den32 J*factor32 J:=by unfold den den32 factor32;ring
  have P:0<den32 J:=by unfold den32;positivity
  rw [E]
  calc
    _=factor32 J*((num32 J/den32 J)*den32 J):=by ring
    _=num32 J*factor32 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear32
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
