import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 13. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
open MellinOddKKFifthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

theorem raw13 (J:ℚ):term13 J=rawNum13 J/rawDen13 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 1) (older (J+2*1) 1) (wave (J+2*1) 1 1)
    (S1Num J) (S1Den J) (old1Num (J+2*1)) (old1Den (J+2*1))
    (w11Num (J+2*1)) (w11Den (J+2*1)) (S1_exact J) (old1Eq (J+2*1)) (w11Eq (J+2*1))

theorem reduced13 {J:ℚ} (H:0≤J):term13 J=num13 J/den13 J:=by
  rw [raw13]
  have N:rawNum13 J=num13 J*cancel13 J:=by
    unfold rawNum13 num13 cancel13 S1Num old1Num w11Num spin0Num
    ring
  have D:rawDen13 J=den13 J*cancel13 J:=by
    unfold rawDen13 den13 cancel13 old1Den S1Den w11Den spin0Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
