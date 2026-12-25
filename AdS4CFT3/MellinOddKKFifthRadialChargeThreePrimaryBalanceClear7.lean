import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 7. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

theorem raw7 (J:ℚ):term7 J=rawNum7 J/rawDen7 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 0) (wave (J+2*1) 0 1)
    (S1Num J) (S1Den J) (old0Num (J+2*1)) (old0Den (J+2*1))
    (w01Num (J+2*1)) (w01Den (J+2*1)) (S1_exact J) (old0Eq (J+2*1)) (w01Eq (J+2*1))

theorem reduced7 {J:ℚ} (H:0≤J):term7 J=num7 J/den7 J:=by
  rw [raw7]
  have N:rawNum7 J=num7 J*cancel7 J:=by
    unfold rawNum7 num7 cancel7 S1Num w01Num old0Num spin0Num
    ring
  have D:rawDen7 J=den7 J*cancel7 J:=by
    unfold rawDen7 den7 cancel7 S1Den w01Den old0Den spin0Den
    ring
  have C:cancel7 J≠0:=by unfold cancel7;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear7 {J:ℚ} (H:0≤J):den J*term7 J=num7 J*factor7 J:=by
  rw [reduced7 H]
  have E:den J=den7 J*factor7 J:=by unfold den den7 factor7;ring
  have P:0<den7 J:=by unfold den7;positivity
  rw [E]
  calc
    _=factor7 J*((num7 J/den7 J)*den7 J):=by ring
    _=num7 J*factor7 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear7
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
