import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 2 of the physical τ13 shell. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddKKThirdRadialPrimaryFactor (X3 W3)
open MellinOddKKThirdRadialIntermediateShellForms (wave1 wave2)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
noncomputable section

theorem component2_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component2_1 (J:ℚ):wave1 (7/2) (J+2)=(-(J + 1)*(J + 2)*(J + 11/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(49*J + 7*(J + 2)^2 + 683/4))/(28*(2*J + 3)*(2*J + 8)*(2*J + 10)*(2*J + 12)*(2*J + 14)*(2*J + 17)*(2*J + 19)):=by
  unfold wave1
  all_goals (congr 1 <;> ring)

theorem raw2 (J:ℚ):term2 J=rawNum2 J/rawDen2 J:=by
  unfold term2 rawNum2 rawDen2
  rw [component2_0 J,component2_1 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  rw [raw2]
  have N:rawNum2 J=num2 J*cancel2 J:=by unfold rawNum2 num2 cancel2;ring
  have D:rawDen2 J=den2 J*cancel2 J:=by unfold rawDen2 den2 cancel2;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthShellData
