import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
/-! Exact original charge-7, inward-4 physical residue contribution 19. -/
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

theorem raw19 (J:ℚ):term19 J=rawNum19 J/rawDen19 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two (gain J) (headRatio J)
    (gNum J) (gDen J) (hNum J) (hDen J) (gEq J) (hEq J)

theorem reduced19 {J:ℚ} (H:0≤J):term19 J=num19 J/den19 J:=by
  rw [raw19]
  have N:rawNum19 J=num19 J*cancel19 J:=by
    unfold rawNum19 num19 cancel19 hNum gNum
    ring
  have D:rawDen19 J=den19 J*cancel19 J:=by
    unfold rawDen19 den19 cancel19 gDen hDen
    ring
  have C:cancel19 J≠0:=by unfold cancel19;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear19 {J:ℚ} (H:0≤J):den J*term19 J=num19 J*factor19 J:=by
  rw [reduced19 H]
  have E:den J=den19 J*factor19 J:=by unfold den den19 factor19;ring
  have P:0<den19 J:=by unfold den19;positivity
  rw [E]
  calc
    _=factor19 J*((num19 J/den19 J)*den19 J):=by ring
    _=num19 J*factor19 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear19
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryBalanceData
