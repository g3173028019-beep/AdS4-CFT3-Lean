import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 2. -/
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

theorem raw2 (J:ℚ):term2 J=rawNum2 J/rawDen2 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (7/2) J 6) (MellinOddKKSixthRadialClosedSource.c2 (7/2)*MellinOddKKFourthRadialClosedSource.poleFour (9) J)
    (RNum J) (RDen J) (b2Num J) (b2Den J) (R_exact J) (b2Eq J)

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  rw [raw2]
  have N:rawNum2 J=num2 J*cancel2 J:=by
    unfold rawNum2 num2 cancel2 b2Num RNum rad0Num rad1Num rad2Num rad3Num rad4Num rad5Num
    ring
  have D:rawDen2 J=den2 J*cancel2 J:=by
    unfold rawDen2 den2 cancel2 b2Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den rad5Den
    ring
  have C:cancel2 J≠0:=by unfold cancel2;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear2 {J:ℚ} (H:0≤J):den J*term2 J=num2 J*factor2 J:=by
  rw [reduced2 H]
  have E:den J=den2 J*factor2 J:=by unfold den den2 factor2;ring
  have P:0<den2 J:=by unfold den2;positivity
  rw [E]
  calc
    _=factor2 J*((num2 J/den2 J)*den2 J):=by ring
    _=num2 J*factor2 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear2
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
