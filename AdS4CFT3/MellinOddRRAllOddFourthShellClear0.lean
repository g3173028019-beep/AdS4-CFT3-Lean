import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 0 of the physical τ13 shell. -/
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

theorem component0_0 (J:ℚ):MellinOddRRAllOddFourthRawRatio.ratio J=(5*(2*J + 7)*(2*J + 9)*(2*J + 11)*(192*J^8 + 9216*J^7 + 210895*J^6 + 2947356*J^5 + 27205578*J^4 + 168521904*J^3 + 681861225*J^2 + 1648348524*J + 1819610960))/(10752*(J + 2)*(J + 3)*(J + 4)^2*(J + 5)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)):=by
  unfold MellinOddRRAllOddFourthRawRatio.ratio MellinOddRRAllOddFourthRawRatio.poly
  all_goals (congr 1 <;> ring)

theorem raw0 (J:ℚ):term0 J=rawNum0 J/rawDen0 J:=by
  unfold term0 rawNum0 rawDen0
  rw [component0_0 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced0 {J:ℚ} (H:0≤J):term0 J=num0 J/den0 J:=by
  rw [raw0]
  have N:rawNum0 J=num0 J*cancel0 J:=by unfold rawNum0 num0 cancel0;ring
  have D:rawDen0 J=den0 J*cancel0 J:=by unfold rawDen0 den0 cancel0;ring
  have C:cancel0 J≠0:=by unfold cancel0;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear0 {J:ℚ} (H:0≤J):den J*term0 J=num0 J*factor0 J:=by
  rw [reduced0 H]
  have E:den J=den0 J*factor0 J:=by unfold den den0 factor0;ring
  have P:0<den0 J:=by unfold den0;positivity
  rw [E]
  calc
    _=factor0 J*((num0 J/den0 J)*den0 J):=by ring
    _=num0 J*factor0 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear0
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
