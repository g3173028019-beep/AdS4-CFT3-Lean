import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Raw
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Numerator
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceClear15Denominator
import AdS4CFT3.MellinOddKKPhysicalFractionAttachment
import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-5 physical residue contribution 15. -/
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

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:=numFactor15 J
  have D:=denFactor15 J
  have C:cancel15 J≠0:=by unfold cancel15;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear15 {J:ℚ} (H:0≤J):den J*term15 J=num15 J*factor15 J:=by
  rw [reduced15 H]
  have E:den J=den15 J*factor15 J:=by unfold den den15 factor15;ring
  have P:0<den15 J:=by unfold den15;positivity
  rw [E]
  calc
    _=factor15 J*((num15 J/den15 J)*den15 J):=by ring
    _=num15 J*factor15 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear15
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryBalanceData
