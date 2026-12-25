import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 4. -/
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

theorem raw4 (J:ℚ):term4 J=rawNum4 J/rawDen4 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (7/2) J 6) (MellinOddKKSixthRadialClosedSource.c4 (7/2)*MellinOddKKSecondRadialClosedSource.poleTwo (9) J)
    (RNum J) (RDen J) (b4Num J) (b4Den J) (R_exact J) (b4Eq J)

theorem reduced4 {J:ℚ} (H:0≤J):term4 J=num4 J/den4 J:=by
  rw [raw4]
  have N:rawNum4 J=num4 J*cancel4 J:=by
    unfold rawNum4 num4 cancel4 b4Num RNum rad0Num rad1Num rad2Num rad3Num rad4Num rad5Num
    ring
  have D:rawDen4 J=den4 J*cancel4 J:=by
    unfold rawDen4 den4 cancel4 b4Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den rad5Den
    ring
  have C:cancel4 J≠0:=by unfold cancel4;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear4 {J:ℚ} (H:0≤J):den J*term4 J=num4 J*factor4 J:=by
  rw [reduced4 H]
  have E:den J=den4 J*factor4 J:=by unfold den den4 factor4;ring
  have P:0<den4 J:=by unfold den4;positivity
  rw [E]
  calc
    _=factor4 J*((num4 J/den4 J)*den4 J):=by ring
    _=num4 J*factor4 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear4
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
