import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
/-! Exact original charge-3, inward-5 physical residue contribution 19. -/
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

theorem raw19 (J:ℚ):term19 J=rawNum19 J/rawDen19 J:=by
  exact MellinOddKKPhysicalFractionAttachment.three
    (spinProduct (7/2) J 2) (older (J+2*2) 2) (wave (J+2*2) 2 2)
    (S2Num J) (S2Den J) (old2Num (J+2*2)) (old2Den (J+2*2))
    (w22Num (J+2*2)) (w22Den (J+2*2)) (S2_exact J) (old2Eq (J+2*2)) (w22Eq (J+2*2))

theorem reduced19 {J:ℚ} (H:0≤J):term19 J=num19 J/den19 J:=by
  rw [raw19]
  have N:rawNum19 J=num19 J*cancel19 J:=by
    unfold rawNum19 num19 cancel19 old2Num w22Num S2Num spin0Num spin1Num
    ring
  have D:rawDen19 J=den19 J*cancel19 J:=by
    unfold rawDen19 den19 cancel19 w22Den old2Den S2Den spin0Den spin1Den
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
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryBalanceData
