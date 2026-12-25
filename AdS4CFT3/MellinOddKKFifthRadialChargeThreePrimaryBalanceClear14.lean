import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 14. -/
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

theorem raw14 (J:ℚ):term14 J=rawNum14 J/rawDen14 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 1) (wave (J+2*2) 1 2)
    (S2Num J) (S2Den J) (old1Num (J+2*2)) (old1Den (J+2*2))
    (w12Num (J+2*2)) (w12Den (J+2*2)) (S2_exact J) (old1Eq (J+2*2)) (w12Eq (J+2*2))

theorem reduced14 {J:ℚ} (H:0≤J):term14 J=num14 J/den14 J:=by
  rw [raw14]
  have N:rawNum14 J=num14 J*cancel14 J:=by
    unfold rawNum14 num14 cancel14 old1Num w12Num S2Num spin0Num spin1Num
    ring
  have D:rawDen14 J=den14 J*cancel14 J:=by
    unfold rawDen14 den14 cancel14 old1Den S2Den w12Den spin0Den spin1Den
    ring
  have C:cancel14 J≠0:=by unfold cancel14;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear14 {J:ℚ} (H:0≤J):den J*term14 J=num14 J*factor14 J:=by
  rw [reduced14 H]
  have E:den J=den14 J*factor14 J:=by unfold den den14 factor14;ring
  have P:0<den14 J:=by unfold den14;positivity
  rw [E]
  calc
    _=factor14 J*((num14 J/den14 J)*den14 J):=by ring
    _=num14 J*factor14 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear14
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
