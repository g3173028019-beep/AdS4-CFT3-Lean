import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 34. -/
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

theorem raw34 (J:ℚ):term34 J=rawNum34 J/rawDen34 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two (gain J) (headRatio J)
    (gNum J) (gDen J) (hNum J) (hDen J) (gEq J) (hEq J)

theorem reduced34 {J:ℚ} (H:0≤J):term34 J=num34 J/den34 J:=by
  rw [raw34]
  have N:rawNum34 J=num34 J*cancel34 J:=by
    unfold rawNum34 num34 cancel34 hNum gNum
    ring
  have D:rawDen34 J=den34 J*cancel34 J:=by
    unfold rawDen34 den34 cancel34 gDen hDen
    ring
  have C:cancel34 J≠0:=by unfold cancel34;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear34 {J:ℚ} (H:0≤J):den J*term34 J=num34 J*factor34 J:=by
  rw [reduced34 H]
  have E:den J=den34 J*factor34 J:=by unfold den den34 factor34;ring
  have P:0<den34 J:=by unfold den34;positivity
  rw [E]
  calc
    _=factor34 J*((num34 J/den34 J)*den34 J):=by ring
    _=num34 J*factor34 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear34
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
