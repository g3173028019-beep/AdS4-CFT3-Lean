import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 6. -/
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

theorem raw6 (J:ℚ):term6 J=rawNum6 J/rawDen6 J:=by
  unfold term6 rawNum6 rawDen6 ancestor
  rw [S1_exact,old0Eq,w01Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  rw [raw6]
  have N:rawNum6 J=num6 J*cancel6 J:=by
    unfold rawNum6 num6 cancel6 S1Num w01Num old0Num spin0Num
    ring
  have D:rawDen6 J=den6 J*cancel6 J:=by
    unfold rawDen6 den6 cancel6 S1Den w01Den old0Den spin0Den
    ring
  have C:cancel6 J≠0:=by unfold cancel6;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear6 {J:ℚ} (H:0≤J):den J*term6 J=num6 J*factor6 J:=by
  rw [reduced6 H]
  have E:den J=den6 J*factor6 J:=by unfold den den6 factor6;ring
  have P:0<den6 J:=by unfold den6;positivity
  rw [E]
  calc
    _=factor6 J*((num6 J/den6 J)*den6 J):=by ring
    _=num6 J*factor6 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear6
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
