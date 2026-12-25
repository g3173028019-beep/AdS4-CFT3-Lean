import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 20. -/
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

theorem raw20 (J:ℚ):term20 J=rawNum20 J/rawDen20 J:=by
  unfold term20 ancestor rawNum20 rawDen20
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 3) (older (J+2*3) 2) (wave (J+2*3) 2 3)
    (S3Num J) (S3Den J) (old2Num (J+2*3)) (old2Den (J+2*3))
    (w23Num (J+2*3)) (w23Den (J+2*3)) (S3_exact J) (old2Eq (J+2*3)) (w23Eq (J+2*3))

theorem reduced20 {J:ℚ} (H:0≤J):term20 J=num20 J/den20 J:=by
  rw [raw20]
  have N:rawNum20 J=num20 J*cancel20 J:=by
    unfold rawNum20 num20 cancel20 w23Num old2Num S3Num spin0Num spin1Num spin2Num
    ring
  have D:rawDen20 J=den20 J*cancel20 J:=by
    unfold rawDen20 den20 cancel20 w23Den old2Den S3Den spin0Den spin1Den spin2Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
