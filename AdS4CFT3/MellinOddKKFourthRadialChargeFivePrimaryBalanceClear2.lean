import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
/-! Exact original charge-5, inward-4 physical residue contribution 2. -/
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

theorem raw2 (J:ℚ):term2 J=rawNum2 J/rawDen2 J:=by
  unfold term2 rawNum2 rawDen2 
  rw [R_exact,b2Eq]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  rw [raw2]
  have N:rawNum2 J=num2 J*cancel2 J:=by
    unfold rawNum2 num2 cancel2 RNum b2Num rad0Num rad1Num rad2Num rad3Num
    ring
  have D:rawDen2 J=den2 J*cancel2 J:=by
    unfold rawDen2 den2 cancel2 RDen b2Den rad0Den rad1Den rad2Den rad3Den
    ring
  have C:cancel2 J≠0:=by unfold cancel2;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear2 {J:ℚ} (H:0≤J):den J*term2 J=num2 J*factor2 J:=by
  rw [reduced2 H]
  have E:den J=den2 J*factor2 J:=by unfold den den2 factor2;ring
  have P:0<den2 J:=by unfold den2;positivity
  rw [E]
  calc
    _=factor2 J*((num2 J/den2 J)*den2 J):=by ring
    _=num2 J*factor2 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear2
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryBalanceData
