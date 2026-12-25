import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 4 of the physical τ13 shell. -/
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

theorem component4_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component4_1 (J:ℚ):shapeShift (J+2)=((J + 3)*(2*J + 11)*(2*J + 13))/(64*(J + 5)*(J + 6)*(J + 9)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component4_2 (J:ℚ):shapeShift (J+4)=((J + 5)*(2*J + 15)*(2*J + 17))/(64*(J + 7)*(J + 8)*(J + 11)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component4_3 (J:ℚ):W3 (J+6)=(-4*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 5)*(J + 6))/(3*(2*J + 7)*(2*J + 9)*(2*J + 11)):=by
  unfold W3
  all_goals (congr 1 <;> ring)

theorem raw4 (J:ℚ):term4 J=rawNum4 J/rawDen4 J:=by
  unfold term4 rawNum4 rawDen4
  rw [component4_0 J,component4_1 J,component4_2 J,component4_3 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced4 {J:ℚ} (H:0≤J):term4 J=num4 J/den4 J:=by
  rw [raw4]
  have N:rawNum4 J=num4 J*cancel4 J:=by unfold rawNum4 num4 cancel4;ring
  have D:rawDen4 J=den4 J*cancel4 J:=by unfold rawDen4 den4 cancel4;ring
  have C:cancel4 J≠0:=by unfold cancel4;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear4 {J:ℚ} (H:0≤J):den J*term4 J=num4 J*factor4 J:=by
  rw [reduced4 H]
  have E:den J=den4 J*factor4 J:=by unfold den den4 factor4;ring
  have P:0<den4 J:=by unfold den4;positivity
  rw [E]
  calc
    _=factor4 J*((num4 J/den4 J)*den4 J):=by ring
    _=num4 J*factor4 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear4
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
