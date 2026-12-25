import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 5. -/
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

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  unfold term5 rawNum5 rawDen5 ancestor
  rw [S0_exact,old0Eq,w00Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by
    unfold rawNum5 num5 cancel5 S0Num w00Num old0Num
    ring
  have D:rawDen5 J=den5 J*cancel5 J:=by
    unfold rawDen5 den5 cancel5 old0Den w00Den S0Den
    ring
  have C:cancel5 J≠0:=by unfold cancel5;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear5 {J:ℚ} (H:0≤J):den J*term5 J=num5 J*factor5 J:=by
  rw [reduced5 H]
  have E:den J=den5 J*factor5 J:=by unfold den den5 factor5;ring
  have P:0<den5 J:=by unfold den5;positivity
  rw [E]
  calc
    _=factor5 J*((num5 J/den5 J)*den5 J):=by ring
    _=num5 J*factor5 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear5
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
