import AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
/-! Exact original p3 q4 residue contribution 3. -/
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

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  unfold term3 rawNum3 rawDen3 
  rw [R_exact,b3Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced3 {J:ℚ} (H:0≤J):term3 J=num3 J/den3 J:=by
  rw [raw3]
  have N:rawNum3 J=num3 J*cancel3 J:=by
    unfold rawNum3 num3 cancel3 b3Num RNum rad0Num rad1Num rad2Num rad3Num
    ring
  have D:rawDen3 J=den3 J*cancel3 J:=by
    unfold rawDen3 den3 cancel3 b3Den RDen rad0Den rad1Den rad2Den rad3Den
    ring
  have C:cancel3 J≠0:=by unfold cancel3;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear3 {J:ℚ} (H:0≤J):den J*term3 J=num3 J*factor3 J:=by
  rw [reduced3 H]
  have E:den J=den3 J*factor3 J:=by unfold den den3 factor3;ring
  have P:0<den3 J:=by unfold den3;positivity
  rw [E]
  calc
    _=factor3 J*((num3 J/den3 J)*den3 J):=by ring
    _=num3 J*factor3 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear3
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreePrimaryBalanceData
