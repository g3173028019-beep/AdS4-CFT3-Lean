import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 0. -/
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

theorem raw0 (J:ℚ):term0 J=rawNum0 J/rawDen0 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (7/2) J 6) (MellinOddKKSixthRadialClosedSource.c0 (7/2)*MellinOddKKSixthRadialClosedSource.poleSix (9) J)
    (RNum J) (RDen J) (b0Num J) (b0Den J) (R_exact J) (b0Eq J)

theorem reduced0 {J:ℚ} (H:0≤J):term0 J=num0 J/den0 J:=by
  rw [raw0]
  have N:rawNum0 J=num0 J*cancel0 J:=by
    unfold rawNum0 num0 cancel0 RNum b0Num rad0Num rad1Num rad2Num rad3Num rad4Num rad5Num
    ring
  have D:rawDen0 J=den0 J*cancel0 J:=by
    unfold rawDen0 den0 cancel0 b0Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den rad5Den
    ring
  have C:cancel0 J≠0:=by unfold cancel0;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear0 {J:ℚ} (H:0≤J):den J*term0 J=num0 J*factor0 J:=by
  rw [reduced0 H]
  have E:den J=den0 J*factor0 J:=by unfold den den0 factor0;ring
  have P:0<den0 J:=by unfold den0;positivity
  rw [E]
  calc
    _=factor0 J*((num0 J/den0 J)*den0 J):=by ring
    _=num0 J*factor0 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear0
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
