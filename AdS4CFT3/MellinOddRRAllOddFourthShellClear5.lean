import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 5 of the physical τ13 shell. -/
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

theorem component5_0 (J:ℚ):deltaOne (J+0)=(15*(J + 5)*(2*J + 7)*(3*J^4 + 48*J^3 + 424*J^2 + 1856*J + 1977))/(28*(J + 2)*(J + 4)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 13)):=by
  unfold deltaOne
  all_goals (congr 1 <;> ring)

theorem component5_1 (J:ℚ):highest (9/2) (J+0)=((J + 9/2)^2*(J + 11/2)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11))/(8*(2*J + 8)*(2*J + 10)^2*(2*J + 12)*(2*J + 17)*(2*J + 19)):=by
  unfold highest
  all_goals (congr 1 <;> ring)

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  unfold term5 rawNum5 rawDen5
  rw [component5_0 J,component5_1 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by unfold rawNum5 num5 cancel5;ring
  have D:rawDen5 J=den5 J*cancel5 J:=by unfold rawDen5 den5 cancel5;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthShellData
