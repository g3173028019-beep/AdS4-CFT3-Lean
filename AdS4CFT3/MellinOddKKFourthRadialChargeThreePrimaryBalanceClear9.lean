import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
/-! Exact original p3 q4 residue contribution 9. -/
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

theorem raw9 (J:ℚ):term9 J=rawNum9 J/rawDen9 J:=by
  unfold term9 rawNum9 rawDen9 ancestor
  rw [S4_exact,old0Eq,w04Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced9 {J:ℚ} (H:0≤J):term9 J=num9 J/den9 J:=by
  rw [raw9]
  have N:rawNum9 J=num9 J*cancel9 J:=by
    unfold rawNum9 num9 cancel9 w04Num S4Num old0Num spin0Num spin1Num spin2Num spin3Num
    ring
  have D:rawDen9 J=den9 J*cancel9 J:=by
    unfold rawDen9 den9 cancel9 S4Den w04Den old0Den spin0Den spin1Den spin2Den spin3Den
    ring
  have C:cancel9 J≠0:=by unfold cancel9;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear9 {J:ℚ} (H:0≤J):den J*term9 J=num9 J*factor9 J:=by
  rw [reduced9 H]
  have E:den J=den9 J*factor9 J:=by unfold den den9 factor9;ring
  have P:0<den9 J:=by unfold den9;positivity
  rw [E]
  calc
    _=factor9 J*((num9 J/den9 J)*den9 J):=by ring
    _=num9 J*factor9 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear9
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
