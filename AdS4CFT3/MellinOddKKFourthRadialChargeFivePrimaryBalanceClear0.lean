import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 0. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
open MellinOddKKFourthRadialChargeFivePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeFivePrimaryData
noncomputable section

theorem raw0 (J:ℚ):term0 J=rawNum0 J/rawDen0 J:=by
  unfold term0 rawNum0 rawDen0 
  rw [R_exact,b0Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced0 {J:ℚ} (H:0≤J):term0 J=num0 J/den0 J:=by
  rw [raw0]
  have N:rawNum0 J=num0 J*cancel0 J:=by
    unfold rawNum0 num0 cancel0 b0Num RNum rad0Num rad1Num rad2Num rad3Num
    ring
  have D:rawDen0 J=den0 J*cancel0 J:=by
    unfold rawDen0 den0 cancel0 b0Den RDen rad0Den rad1Den rad2Den rad3Den
    ring
  have C:cancel0 J≠0:=by unfold cancel0;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear0 {J:ℚ} (H:0≤J):den J*term0 J=num0 J*factor0 J:=by
  rw [reduced0 H]
  have E:den J=den0 J*factor0 J:=by unfold den den0 factor0;ring
  have P:0<den0 J:=by unfold den0;positivity
  rw [E]
  calc
    _=factor0 J*((num0 J/den0 J)*den0 J):=by ring
    _=num0 J*factor0 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear0
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
