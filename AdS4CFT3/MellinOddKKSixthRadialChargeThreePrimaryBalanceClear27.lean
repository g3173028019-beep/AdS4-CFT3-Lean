import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 27. -/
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

theorem raw27 (J:ℚ):term27 J=rawNum27 J/rawDen27 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 3) (wave (J+2*2) 3 2)
    (S2Num J) (S2Den J) (old3Num (J+2*2)) (old3Den (J+2*2))
    (w32Num (J+2*2)) (w32Den (J+2*2)) (S2_exact J) (old3Eq (J+2*2)) (w32Eq (J+2*2))

theorem reduced27 {J:ℚ} (H:0≤J):term27 J=num27 J/den27 J:=by
  rw [raw27]
  have N:rawNum27 J=num27 J*cancel27 J:=by
    unfold rawNum27 num27 cancel27 old3Num w32Num S2Num spin0Num spin1Num
    ring
  have D:rawDen27 J=den27 J*cancel27 J:=by
    unfold rawDen27 den27 cancel27 w32Den S2Den old3Den spin0Den spin1Den
    ring
  have C:cancel27 J≠0:=by unfold cancel27;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear27 {J:ℚ} (H:0≤J):den J*term27 J=num27 J*factor27 J:=by
  rw [reduced27 H]
  have E:den J=den27 J*factor27 J:=by unfold den den27 factor27;ring
  have P:0<den27 J:=by unfold den27;positivity
  rw [E]
  calc
    _=factor27 J*((num27 J/den27 J)*den27 J):=by ring
    _=num27 J*factor27 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear27
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
