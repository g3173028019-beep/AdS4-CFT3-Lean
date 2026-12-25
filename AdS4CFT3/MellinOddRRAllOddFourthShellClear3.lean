import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 3 of the physical τ13 shell. -/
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

theorem component3_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component3_1 (J:ℚ):shapeShift (J+2)=((J + 3)*(2*J + 11)*(2*J + 13))/(64*(J + 5)*(J + 6)*(J + 9)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component3_2 (J:ℚ):wave2 (7/2) (J+4)=((J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 10)*(J + 11)*(35*J + 7*(J + 4)^2 + 683/4))/(7*(2*J + 5)*(2*J + 7)*(2*J + 10)*(2*J + 16)*(2*J + 21)):=by
  unfold wave2
  all_goals (congr 1 <;> ring)

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  unfold term3 rawNum3 rawDen3
  rw [component3_0 J,component3_1 J,component3_2 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced3 {J:ℚ} (H:0≤J):term3 J=num3 J/den3 J:=by
  rw [raw3]
  have N:rawNum3 J=num3 J*cancel3 J:=by unfold rawNum3 num3 cancel3;ring
  have D:rawDen3 J=den3 J*cancel3 J:=by unfold rawDen3 den3 cancel3;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthShellData
