import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 8 of the physical τ13 shell. -/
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

theorem component8_0 (J:ℚ):deltaTwo (J+0)=(11*(2*J + 7)*(2*J + 9)*(9*J^8 + 360*J^7 + 7180*J^6 + 89400*J^5 + 735257*J^4 + 4005140*J^3 + 13435470*J^2 + 23097700*J + 14815434))/(84*(J + 2)*(J + 3)*(J + 4)*(J + 7)*(J + 8)*(J + 9)*(2*J + 3)*(2*J + 5)*(2*J + 15)*(2*J + 17)):=by
  unfold deltaTwo MellinOddRRAllOddThirdShellData.num6 MellinOddRRAllOddThirdShellData.den6
  all_goals (congr 1 <;> ring)

theorem component8_1 (J:ℚ):X (11/2) (J+0)=((J + 11/2)^2*(J + 10)*(J + 11))/(2*(2*J + 10)*(2*J + 12)*(2*J + 21)):=by
  unfold X
  all_goals (congr 1 <;> ring)

theorem raw8 (J:ℚ):term8 J=rawNum8 J/rawDen8 J:=by
  unfold term8 rawNum8 rawDen8
  rw [component8_0 J,component8_1 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced8 {J:ℚ} (H:0≤J):term8 J=num8 J/den8 J:=by
  rw [raw8]
  have N:rawNum8 J=num8 J*cancel8 J:=by unfold rawNum8 num8 cancel8;ring
  have D:rawDen8 J=den8 J*cancel8 J:=by unfold rawDen8 den8 cancel8;ring
  have C:cancel8 J≠0:=by unfold cancel8;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear8 {J:ℚ} (H:0≤J):den J*term8 J=num8 J*factor8 J:=by
  rw [reduced8 H]
  have E:den J=den8 J*factor8 J:=by unfold den den8 factor8;ring
  have P:0<den8 J:=by unfold den8;positivity
  rw [E]
  calc
    _=factor8 J*((num8 J/den8 J)*den8 J):=by ring
    _=num8 J*factor8 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear8
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
