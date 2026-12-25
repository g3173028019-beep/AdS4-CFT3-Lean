import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-6 physical residue contribution 19. -/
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

theorem raw19 (J:ℚ):term19 J=rawNum19 J/rawDen19 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 5) (older (J+2*5) 1) (wave (J+2*5) 1 5)
    (S5Num J) (S5Den J) (old1Num (J+2*5)) (old1Den (J+2*5))
    (w15Num (J+2*5)) (w15Den (J+2*5)) (S5_exact J) (old1Eq (J+2*5)) (w15Eq (J+2*5))

theorem reduced19 {J:ℚ} (H:0≤J):term19 J=num19 J/den19 J:=by
  rw [raw19]
  have N:rawNum19 J=num19 J*cancel19 J:=by
    unfold rawNum19 num19 cancel19 old1Num S5Num w15Num spin0Num spin1Num spin2Num spin3Num spin4Num
    ring
  have D:rawDen19 J=den19 J*cancel19 J:=by
    unfold rawDen19 den19 cancel19 w15Den S5Den old1Den spin0Den spin1Den spin2Den spin3Den spin4Den
    ring
  have C:cancel19 J≠0:=by unfold cancel19;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear19 {J:ℚ} (H:0≤J):den J*term19 J=num19 J*factor19 J:=by
  rw [reduced19 H]
  have E:den J=den19 J*factor19 J:=by unfold den den19 factor19;ring
  have P:0<den19 J:=by unfold den19;positivity
  rw [E]
  calc
    _=factor19 J*((num19 J/den19 J)*den19 J):=by ring
    _=num19 J*factor19 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear19
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryBalanceData
