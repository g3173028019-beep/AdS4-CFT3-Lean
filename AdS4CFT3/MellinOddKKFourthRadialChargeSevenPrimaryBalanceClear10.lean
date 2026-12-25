import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 10. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
open MellinOddKKFourthRadialChargeSevenPrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem raw10 (J:ℚ):term10 J=rawNum10 J/rawDen10 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (11/2) J 0) (older (J+2*0) 1) (wave (J+2*0) 1 0)
    (S0Num J) (S0Den J) (old1Num (J+2*0)) (old1Den (J+2*0))
    (w10Num (J+2*0)) (w10Den (J+2*0)) (S0_exact J) (old1Eq (J+2*0)) (w10Eq (J+2*0))

theorem reduced10 {J:ℚ} (H:0≤J):term10 J=num10 J/den10 J:=by
  rw [raw10]
  have N:rawNum10 J=num10 J*cancel10 J:=by
    unfold rawNum10 num10 cancel10 old1Num w10Num S0Num
    ring
  have D:rawDen10 J=den10 J*cancel10 J:=by
    unfold rawDen10 den10 cancel10 S0Den old1Den w10Den
    ring
  have C:cancel10 J≠0:=by unfold cancel10;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear10 {J:ℚ} (H:0≤J):den J*term10 J=num10 J*factor10 J:=by
  rw [reduced10 H]
  have E:den J=den10 J*factor10 J:=by unfold den den10 factor10;ring
  have P:0<den10 J:=by unfold den10;positivity
  rw [E]
  calc
    _=factor10 J*((num10 J/den10 J)*den10 J):=by ring
    _=num10 J*factor10 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear10
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
