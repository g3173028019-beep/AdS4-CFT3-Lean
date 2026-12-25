import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 26. -/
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

theorem raw26 (J:ℚ):term26 J=rawNum26 J/rawDen26 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 3) (wave (J+2*1) 3 1)
    (S1Num J) (S1Den J) (old3Num (J+2*1)) (old3Den (J+2*1))
    (w31Num (J+2*1)) (w31Den (J+2*1)) (S1_exact J) (old3Eq (J+2*1)) (w31Eq (J+2*1))

theorem reduced26 {J:ℚ} (H:0≤J):term26 J=num26 J/den26 J:=by
  rw [raw26]
  have N:rawNum26 J=num26 J*cancel26 J:=by
    unfold rawNum26 num26 cancel26 old3Num S1Num w31Num spin0Num
    ring
  have D:rawDen26 J=den26 J*cancel26 J:=by
    unfold rawDen26 den26 cancel26 S1Den old3Den w31Den spin0Den
    ring
  have C:cancel26 J≠0:=by unfold cancel26;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear26 {J:ℚ} (H:0≤J):den J*term26 J=num26 J*factor26 J:=by
  rw [reduced26 H]
  have E:den J=den26 J*factor26 J:=by unfold den den26 factor26;ring
  have P:0<den26 J:=by unfold den26;positivity
  rw [E]
  calc
    _=factor26 J*((num26 J/den26 J)*den26 J):=by ring
    _=num26 J*factor26 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear26
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
