import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 10 of the physical τ13 shell. -/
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

theorem component10_0 (J:ℚ):MellinOddRRAllOddChargeThreeThirdTree.headRatio J=(25*(J + 2)*(J + 3)*(2*J + 9)*(2*J + 11))/(67584*(J + 5)*(J + 6)*(2*J + 3)*(2*J + 5)):=by
  unfold MellinOddRRAllOddChargeThreeThirdTree.headRatio
  all_goals (congr 1 <;> ring)

theorem component10_1 (J:ℚ):MellinOddRRAllOddFourthTreeRatioData.ratio J=(18304*(J + 5)*(3*J^12 + 216*J^11 + 7588*J^10 + 170160*J^9 + 2684554*J^8 + 31109088*J^7 + 269126524*J^6 + 1734315120*J^5 + 8159428493*J^4 + 26809891896*J^3 + 56781337088*J^2 + 67563769920*J + 33337839650))/(35*(J + 2)^2*(J + 3)^2*(J + 4)^2*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 17)*(2*J + 19)*(2*J + 21)):=by
  unfold MellinOddRRAllOddFourthTreeRatioData.ratio MellinOddRRAllOddFourthTreeRatioData.poly
  all_goals (congr 1 <;> ring)

theorem raw10 (J:ℚ):term10 J=rawNum10 J/rawDen10 J:=by
  unfold term10 rawNum10 rawDen10
  rw [component10_0 J,component10_1 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced10 {J:ℚ} (H:0≤J):term10 J=num10 J/den10 J:=by
  rw [raw10]
  have N:rawNum10 J=num10 J*cancel10 J:=by unfold rawNum10 num10 cancel10;ring
  have D:rawDen10 J=den10 J*cancel10 J:=by unfold rawDen10 den10 cancel10;ring
  have C:cancel10 J≠0:=by unfold cancel10;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear10 {J:ℚ} (H:0≤J):den J*term10 J=num10 J*factor10 J:=by
  rw [reduced10 H]
  have E:den J=den10 J*factor10 J:=by unfold den den10 factor10;ring
  have P:0<den10 J:=by unfold den10;positivity
  rw [E]
  calc
    _=factor10 J*((num10 J/den10 J)*den10 J):=by ring
    _=num10 J*factor10 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear10
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
