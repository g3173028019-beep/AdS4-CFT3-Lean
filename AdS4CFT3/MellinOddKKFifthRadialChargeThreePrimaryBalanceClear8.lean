import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 8. -/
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

theorem raw8 (J:ℚ):term8 J=rawNum8 J/rawDen8 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 0) (wave (J+2*2) 0 2)
    (S2Num J) (S2Den J) (old0Num (J+2*2)) (old0Den (J+2*2))
    (w02Num (J+2*2)) (w02Den (J+2*2)) (S2_exact J) (old0Eq (J+2*2)) (w02Eq (J+2*2))

theorem reduced8 {J:ℚ} (H:0≤J):term8 J=num8 J/den8 J:=by
  rw [raw8]
  have N:rawNum8 J=num8 J*cancel8 J:=by
    unfold rawNum8 num8 cancel8 w02Num S2Num old0Num spin0Num spin1Num
    ring
  have D:rawDen8 J=den8 J*cancel8 J:=by
    unfold rawDen8 den8 cancel8 w02Den old0Den S2Den spin0Den spin1Den
    ring
  have C:cancel8 J≠0:=by unfold cancel8;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear8 {J:ℚ} (H:0≤J):den J*term8 J=num8 J*factor8 J:=by
  rw [reduced8 H]
  have E:den J=den8 J*factor8 J:=by unfold den den8 factor8;ring
  have P:0<den8 J:=by unfold den8;positivity
  rw [E]
  calc
    _=factor8 J*((num8 J/den8 J)*den8 J):=by ring
    _=num8 J*factor8 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear8
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
