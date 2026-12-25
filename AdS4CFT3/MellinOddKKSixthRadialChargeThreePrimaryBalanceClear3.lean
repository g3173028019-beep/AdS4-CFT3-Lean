import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 3. -/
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

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (7/2) J 6) (MellinOddKKSixthRadialClosedSource.c3 (7/2)*MellinOddKKThirdRadialClosedSource.poleThree (9) J)
    (RNum J) (RDen J) (b3Num J) (b3Den J) (R_exact J) (b3Eq J)

theorem reduced3 {J:ℚ} (H:0≤J):term3 J=num3 J/den3 J:=by
  rw [raw3]
  have N:rawNum3 J=num3 J*cancel3 J:=by
    unfold rawNum3 num3 cancel3 b3Num RNum rad0Num rad1Num rad2Num rad3Num rad4Num rad5Num
    ring
  have D:rawDen3 J=den3 J*cancel3 J:=by
    unfold rawDen3 den3 cancel3 b3Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den rad5Den
    ring
  have C:cancel3 J≠0:=by unfold cancel3;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear3 {J:ℚ} (H:0≤J):den J*term3 J=num3 J*factor3 J:=by
  rw [reduced3 H]
  have E:den J=den3 J*factor3 J:=by unfold den den3 factor3;ring
  have P:0<den3 J:=by unfold den3;positivity
  rw [E]
  calc
    _=factor3 J*((num3 J/den3 J)*den3 J):=by ring
    _=num3 J*factor3 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear3
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
