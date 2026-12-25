import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 13. -/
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

theorem raw13 (J:ℚ):term13 J=rawNum13 J/rawDen13 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 6) (older (J+2*6) 0) (wave (J+2*6) 0 6)
    (S6Num J) (S6Den J) (old0Num (J+2*6)) (old0Den (J+2*6))
    (w06Num (J+2*6)) (w06Den (J+2*6)) (S6_exact J) (old0Eq (J+2*6)) (w06Eq (J+2*6))

theorem reduced13 {J:ℚ} (H:0≤J):term13 J=num13 J/den13 J:=by
  rw [raw13]
  have N:rawNum13 J=num13 J*cancel13 J:=by
    unfold rawNum13 num13 cancel13 old0Num S6Num w06Num spin0Num spin1Num spin2Num spin3Num spin4Num spin5Num
    ring
  have D:rawDen13 J=den13 J*cancel13 J:=by
    unfold rawDen13 den13 cancel13 w06Den S6Den old0Den spin0Den spin1Den spin2Den spin3Den spin4Den spin5Den
    ring
  have C:cancel13 J≠0:=by unfold cancel13;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear13 {J:ℚ} (H:0≤J):den J*term13 J=num13 J*factor13 J:=by
  rw [reduced13 H]
  have E:den J=den13 J*factor13 J:=by unfold den den13 factor13;ring
  have P:0<den13 J:=by unfold den13;positivity
  rw [E]
  calc
    _=factor13 J*((num13 J/den13 J)*den13 J):=by ring
    _=num13 J*factor13 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear13
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
