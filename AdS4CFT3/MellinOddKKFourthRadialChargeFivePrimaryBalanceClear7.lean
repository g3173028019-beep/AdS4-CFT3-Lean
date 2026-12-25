import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 7. -/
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

theorem raw7 (J:ℚ):term7 J=rawNum7 J/rawDen7 J:=by
  unfold term7 rawNum7 rawDen7 ancestor
  rw [S2_exact,old0Eq,w02Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced7 {J:ℚ} (H:0≤J):term7 J=num7 J/den7 J:=by
  rw [raw7]
  have N:rawNum7 J=num7 J*cancel7 J:=by
    unfold rawNum7 num7 cancel7 w02Num S2Num old0Num spin0Num spin1Num
    ring
  have D:rawDen7 J=den7 J*cancel7 J:=by
    unfold rawDen7 den7 cancel7 w02Den old0Den S2Den spin0Den spin1Den
    ring
  have C:cancel7 J≠0:=by unfold cancel7;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear7 {J:ℚ} (H:0≤J):den J*term7 J=num7 J*factor7 J:=by
  rw [reduced7 H]
  have E:den J=den7 J*factor7 J:=by unfold den den7 factor7;ring
  have P:0<den7 J:=by unfold den7;positivity
  rw [E]
  calc
    _=factor7 J*((num7 J/den7 J)*den7 J):=by ring
    _=num7 J*factor7 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear7
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
