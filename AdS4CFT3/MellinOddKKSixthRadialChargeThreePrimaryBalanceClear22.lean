import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 22. -/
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

theorem raw22 (J:ℚ):term22 J=rawNum22 J/rawDen22 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 2) (wave (J+2*2) 2 2)
    (S2Num J) (S2Den J) (old2Num (J+2*2)) (old2Den (J+2*2))
    (w22Num (J+2*2)) (w22Den (J+2*2)) (S2_exact J) (old2Eq (J+2*2)) (w22Eq (J+2*2))

theorem reduced22 {J:ℚ} (H:0≤J):term22 J=num22 J/den22 J:=by
  rw [raw22]
  have N:rawNum22 J=num22 J*cancel22 J:=by
    unfold rawNum22 num22 cancel22 S2Num old2Num w22Num spin0Num spin1Num
    ring
  have D:rawDen22 J=den22 J*cancel22 J:=by
    unfold rawDen22 den22 cancel22 S2Den old2Den w22Den spin0Den spin1Den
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
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
