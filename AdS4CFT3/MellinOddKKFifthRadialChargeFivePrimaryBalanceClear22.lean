import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 22. -/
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

theorem raw22 (J:ℚ):term22 J=rawNum22 J/rawDen22 J:=by
  unfold term22 ancestor rawNum22 rawDen22
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (9/2) J 1) (older (J+2*1) 3) (wave (J+2*1) 3 1)
    (S1Num J) (S1Den J) (old3Num (J+2*1)) (old3Den (J+2*1))
    (w31Num (J+2*1)) (w31Den (J+2*1)) (S1_exact J) (old3Eq (J+2*1)) (w31Eq (J+2*1))

theorem reduced22 {J:ℚ} (H:0≤J):term22 J=num22 J/den22 J:=by
  rw [raw22]
  have N:rawNum22 J=num22 J*cancel22 J:=by
    unfold rawNum22 num22 cancel22 old3Num S1Num w31Num spin0Num
    ring
  have D:rawDen22 J=den22 J*cancel22 J:=by
    unfold rawDen22 den22 cancel22 S1Den old3Den w31Den spin0Den
    ring
  have C:cancel22 J≠0:=by unfold cancel22;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear22 {J:ℚ} (H:0≤J):den J*term22 J=num22 J*factor22 J:=by
  rw [reduced22 H]
  have E:den J=den22 J*factor22 J:=by unfold den den22 factor22;ring
  have P:0<den22 J:=by unfold den22;positivity
  rw [E]
  calc
    _=factor22 J*((num22 J/den22 J)*den22 J):=by ring
    _=num22 J*factor22 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear22
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
