import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 33. -/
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

theorem raw33 (J:ℚ):term33 J=rawNum33 J/rawDen33 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 5) (wave (J+2*1) 5 1)
    (S1Num J) (S1Den J) (old5Num (J+2*1)) (old5Den (J+2*1))
    (w51Num (J+2*1)) (w51Den (J+2*1)) (S1_exact J) (old5Eq (J+2*1)) (w51Eq (J+2*1))

theorem reduced33 {J:ℚ} (H:0≤J):term33 J=num33 J/den33 J:=by
  rw [raw33]
  have N:rawNum33 J=num33 J*cancel33 J:=by
    unfold rawNum33 num33 cancel33 w51Num S1Num old5Num spin0Num
    ring
  have D:rawDen33 J=den33 J*cancel33 J:=by
    unfold rawDen33 den33 cancel33 S1Den old5Den w51Den spin0Den
    ring
  have C:cancel33 J≠0:=by unfold cancel33;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear33 {J:ℚ} (H:0≤J):den J*term33 J=num33 J*factor33 J:=by
  rw [reduced33 H]
  have E:den J=den33 J*factor33 J:=by unfold den den33 factor33;ring
  have P:0<den33 J:=by unfold den33;positivity
  rw [E]
  calc
    _=factor33 J*((num33 J/den33 J)*den33 J):=by ring
    _=num33 J*factor33 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear33
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
