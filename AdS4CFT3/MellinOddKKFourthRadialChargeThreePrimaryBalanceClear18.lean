import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
/-! Exact original p3 q4 residue contribution 18. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
open MellinOddKKFourthRadialChargeThreePrimaryParts
open Finset
open MellinOddKKRelativeWeightShiftProducts (radialProduct spinProduct)
open MellinOddKKFirstRadialPublishedFactor (shiftA shiftJ angularDifference X Y)
open MellinOddKKSecondRadialPrimaryFactor (simplified)
open MellinOddKKThirdRadialPrimaryFactor (closed X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKFourthRadialChargeThreePrimaryData
noncomputable section

theorem raw18 (J:ℚ):term18 J=rawNum18 J/rawDen18 J:=by
  unfold term18 rawNum18 rawDen18 ancestor
  rw [S1_exact,old3Eq,w31Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced18 {J:ℚ} (H:0≤J):term18 J=num18 J/den18 J:=by
  rw [raw18]
  have N:rawNum18 J=num18 J*cancel18 J:=by
    unfold rawNum18 num18 cancel18 S1Num old3Num w31Num spin0Num
    ring
  have D:rawDen18 J=den18 J*cancel18 J:=by
    unfold rawDen18 den18 cancel18 w31Den S1Den old3Den spin0Den
    ring
  have C:cancel18 J≠0:=by unfold cancel18;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear18 {J:ℚ} (H:0≤J):den J*term18 J=num18 J*factor18 J:=by
  rw [reduced18 H]
  have E:den J=den18 J*factor18 J:=by unfold den den18 factor18;ring
  have P:0<den18 J:=by unfold den18;positivity
  rw [E]
  calc
    _=factor18 J*((num18 J/den18 J)*den18 J):=by ring
    _=num18 J*factor18 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear18
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
