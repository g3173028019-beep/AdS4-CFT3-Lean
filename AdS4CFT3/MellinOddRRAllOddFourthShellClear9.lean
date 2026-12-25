import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 9 of the physical τ13 shell. -/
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

theorem component9_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component9_1 (J:ℚ):deltaTwo (J+2)=(11*(2*J + 11)*(2*J + 13)*(23097700*J + 9*(J + 2)^8 + 360*(J + 2)^7 + 7180*(J + 2)^6 + 89400*(J + 2)^5 + 735257*(J + 2)^4 + 4005140*(J + 2)^3 + 13435470*(J + 2)^2 + 61010834))/(84*(J + 4)*(J + 5)*(J + 6)*(J + 9)*(J + 10)*(J + 11)*(2*J + 7)*(2*J + 9)*(2*J + 19)*(2*J + 21)):=by
  unfold deltaTwo MellinOddRRAllOddThirdShellData.num6 MellinOddRRAllOddThirdShellData.den6
  all_goals (congr 1 <;> ring)

theorem component9_2 (J:ℚ):Y (J+2)=(-2*(J + 1)*(J + 2))/(2*J + 3):=by
  unfold Y
  all_goals (congr 1 <;> ring)

theorem raw9 (J:ℚ):term9 J=rawNum9 J/rawDen9 J:=by
  unfold term9 rawNum9 rawDen9
  rw [component9_0 J,component9_1 J,component9_2 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced9 {J:ℚ} (H:0≤J):term9 J=num9 J/den9 J:=by
  rw [raw9]
  have N:rawNum9 J=num9 J*cancel9 J:=by unfold rawNum9 num9 cancel9;ring
  have D:rawDen9 J=den9 J*cancel9 J:=by unfold rawDen9 den9 cancel9;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthShellData
