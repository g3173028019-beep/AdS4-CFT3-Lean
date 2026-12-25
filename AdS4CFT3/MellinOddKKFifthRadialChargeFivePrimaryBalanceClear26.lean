import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 26. -/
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

theorem raw26 (J:ℚ):term26 J=rawNum26 J/rawDen26 J:=by
  unfold term26 rawNum26 rawDen26
  exact MellinOddKKPhysicalFractionAttachment.two (gain J) (headRatio J)
    (gNum J) (gDen J) (hNum J) (hDen J) (gEq J) (hEq J)

theorem reduced26 {J:ℚ} (H:0≤J):term26 J=num26 J/den26 J:=by
  rw [raw26]
  have N:rawNum26 J=num26 J*cancel26 J:=by
    unfold rawNum26 num26 cancel26 hNum gNum
    ring
  have D:rawDen26 J=den26 J*cancel26 J:=by
    unfold rawDen26 den26 cancel26 gDen hDen
    ring
  have C:cancel26 J≠0:=by unfold cancel26;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear26 {J:ℚ} (H:0≤J):den J*term26 J=num26 J*factor26 J:=by
  rw [reduced26 H]
  have E:den J=den26 J*factor26 J:=by unfold den den26 factor26;ring
  have P:0<den26 J:=by unfold den26;positivity
  rw [E]
  calc
    _=factor26 J*((num26 J/den26 J)*den26 J):=by ring
    _=num26 J*factor26 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear26
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
