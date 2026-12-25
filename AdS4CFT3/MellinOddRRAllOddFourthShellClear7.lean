import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 7 of the physical τ13 shell. -/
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

theorem component7_0 (J:ℚ):shapeShift (J+0)=((J + 1)*(2*J + 7)*(2*J + 9))/(64*(J + 3)*(J + 4)*(J + 7)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component7_1 (J:ℚ):shapeShift (J+2)=((J + 3)*(2*J + 11)*(2*J + 13))/(64*(J + 5)*(J + 6)*(J + 9)):=by
  unfold shapeShift
  all_goals (congr 1 <;> ring)

theorem component7_2 (J:ℚ):deltaOne (J+4)=(15*(J + 9)*(2*J + 15)*(1856*J + 3*(J + 4)^4 + 48*(J + 4)^3 + 424*(J + 4)^2 + 9401))/(28*(J + 6)*(J + 8)*(J + 10)*(J + 11)*(2*J + 11)*(2*J + 21)):=by
  unfold deltaOne
  all_goals (congr 1 <;> ring)

theorem component7_3 (J:ℚ):lowest (J+4)=(2*(J + 1)*(J + 2)*(J + 3)*(J + 4))/((2*J + 5)*(2*J + 7)):=by
  unfold lowest
  all_goals (congr 1 <;> ring)

theorem raw7 (J:ℚ):term7 J=rawNum7 J/rawDen7 J:=by
  unfold term7 rawNum7 rawDen7
  rw [component7_0 J,component7_1 J,component7_2 J,component7_3 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced7 {J:ℚ} (H:0≤J):term7 J=num7 J/den7 J:=by
  rw [raw7]
  have N:rawNum7 J=num7 J*cancel7 J:=by unfold rawNum7 num7 cancel7;ring
  have D:rawDen7 J=den7 J*cancel7 J:=by unfold rawDen7 den7 cancel7;ring
  have C:cancel7 J≠0:=by unfold cancel7;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear7 {J:ℚ} (H:0≤J):den J*term7 J=num7 J*factor7 J:=by
  rw [reduced7 H]
  have E:den J=den7 J*factor7 J:=by unfold den den7 factor7;ring
  have P:0<den7 J:=by unfold den7;positivity
  rw [E]
  calc
    _=factor7 J*((num7 J/den7 J)*den7 J):=by ring
    _=num7 J*factor7 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear7
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
