import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 1. -/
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

theorem raw1 (J:ℚ):term1 J=rawNum1 J/rawDen1 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (7/2) J 6) (MellinOddKKSixthRadialClosedSource.c1 (7/2)*MellinOddKKFifthRadialClosedSource.poleFive (9) J)
    (RNum J) (RDen J) (b1Num J) (b1Den J) (R_exact J) (b1Eq J)

theorem reduced1 {J:ℚ} (H:0≤J):term1 J=num1 J/den1 J:=by
  rw [raw1]
  have N:rawNum1 J=num1 J*cancel1 J:=by
    unfold rawNum1 num1 cancel1 b1Num RNum rad0Num rad1Num rad2Num rad3Num rad4Num rad5Num
    ring
  have D:rawDen1 J=den1 J*cancel1 J:=by
    unfold rawDen1 den1 cancel1 b1Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den rad5Den
    ring
  have C:cancel1 J≠0:=by unfold cancel1;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear1 {J:ℚ} (H:0≤J):den J*term1 J=num1 J*factor1 J:=by
  rw [reduced1 H]
  have E:den J=den1 J*factor1 J:=by unfold den den1 factor1;ring
  have P:0<den1 J:=by unfold den1;positivity
  rw [E]
  calc
    _=factor1 J*((num1 J/den1 J)*den1 J):=by ring
    _=num1 J*factor1 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear1
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
