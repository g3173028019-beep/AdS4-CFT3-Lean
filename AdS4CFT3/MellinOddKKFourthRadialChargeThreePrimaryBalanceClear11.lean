import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
/-! Exact original p3 q4 residue contribution 11. -/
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

theorem raw11 (J:ℚ):term11 J=rawNum11 J/rawDen11 J:=by
  unfold term11 rawNum11 rawDen11 ancestor
  rw [S1_exact,old1Eq,w11Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced11 {J:ℚ} (H:0≤J):term11 J=num11 J/den11 J:=by
  rw [raw11]
  have N:rawNum11 J=num11 J*cancel11 J:=by
    unfold rawNum11 num11 cancel11 S1Num old1Num w11Num spin0Num
    ring
  have D:rawDen11 J=den11 J*cancel11 J:=by
    unfold rawDen11 den11 cancel11 w11Den old1Den S1Den spin0Den
    ring
  have C:cancel11 J≠0:=by unfold cancel11;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear11 {J:ℚ} (H:0≤J):den J*term11 J=num11 J*factor11 J:=by
  rw [reduced11 H]
  have E:den J=den11 J*factor11 J:=by unfold den den11 factor11;ring
  have P:0<den11 J:=by unfold den11;positivity
  rw [E]
  calc
    _=factor11 J*((num11 J/den11 J)*den11 J):=by ring
    _=num11 J*factor11 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear11
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
