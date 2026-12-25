import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 5. -/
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

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  exact MellinOddKKPhysicalFractionAttachment.two
    (radialProduct (9/2) J 5) (MellinOddKKFifthRadialClosedSource.c5 (9/2)/(9))
    (RNum J) (RDen J) (b5Num J) (b5Den J) (R_exact J) (b5Eq J)

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by
    unfold rawNum5 num5 cancel5 b5Num RNum rad0Num rad1Num rad2Num rad3Num rad4Num
    ring
  have D:rawDen5 J=den5 J*cancel5 J:=by
    unfold rawDen5 den5 cancel5 b5Den RDen rad0Den rad1Den rad2Den rad3Den rad4Den
    ring
  have C:cancel5 J≠0:=by unfold cancel5;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear5 {J:ℚ} (H:0≤J):den J*term5 J=num5 J*factor5 J:=by
  rw [reduced5 H]
  have E:den J=den5 J*factor5 J:=by unfold den den5 factor5;ring
  have P:0<den5 J:=by unfold den5;positivity
  rw [E]
  calc
    _=factor5 J*((num5 J/den5 J)*den5 J):=by ring
    _=num5 J*factor5 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear5
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
