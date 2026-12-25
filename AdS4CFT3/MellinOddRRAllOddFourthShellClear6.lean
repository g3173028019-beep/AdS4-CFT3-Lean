import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 6 of the physical τ13 shell. -/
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

theorem component6_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component6_1 (J:ℚ):deltaOne (J+2)=(15*(J + 7)*(2*J + 11)*(1856*J + 3*(J + 2)^4 + 48*(J + 2)^3 + 424*(J + 2)^2 + 5689))/(28*(J + 4)*(J + 6)*(J + 8)*(J + 9)*(2*J + 7)*(2*J + 17)):=by
  unfold deltaOne
  all_goals (congr 1 <;> ring)

theorem component6_2 (J:ℚ):middle (9/2) (J+2)=(-(J + 1)*(J + 2)*(J + 10)*(J + 11)*(144*J + 18*(J + 2)^2 + 1127/2))/(18*(2*J + 3)*(2*J + 10)*(2*J + 14)*(2*J + 21)):=by
  unfold middle
  all_goals (congr 1 <;> ring)

theorem raw6 (J:ℚ):term6 J=rawNum6 J/rawDen6 J:=by
  unfold term6 rawNum6 rawDen6
  rw [component6_0 J,component6_1 J,component6_2 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  rw [raw6]
  have N:rawNum6 J=num6 J*cancel6 J:=by unfold rawNum6 num6 cancel6;ring
  have D:rawDen6 J=den6 J*cancel6 J:=by unfold rawDen6 den6 cancel6;ring
  have C:cancel6 J≠0:=by unfold cancel6;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear6 {J:ℚ} (H:0≤J):den J*term6 J=num6 J*factor6 J:=by
  rw [reduced6 H]
  have E:den J=den6 J*factor6 J:=by unfold den den6 factor6;ring
  have P:0<den6 J:=by unfold den6;positivity
  rw [E]
  calc
    _=factor6 J*((num6 J/den6 J)*den6 J):=by ring
    _=num6 J*factor6 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear6
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
