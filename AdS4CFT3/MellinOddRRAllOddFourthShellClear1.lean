import AdS4CFT3.MellinOddRRAllOddFourthShellData
/-! Exact contribution 1 of the physical τ13 shell. -/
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

theorem component1_0 (J:ℚ):X3 (7/2) (J+0)=((J + 7/2)^2*(J + 9/2)^2*(J + 11/2)^2*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11))/(48*(2*J + 6)*(2*J + 8)^2*(2*J + 10)^2*(2*J + 12)*(2*J + 13)*(2*J + 15)*(2*J + 17)):=by
  unfold X3
  all_goals (congr 1 <;> ring)

theorem raw1 (J:ℚ):term1 J=rawNum1 J/rawDen1 J:=by
  unfold term1 rawNum1 rawDen1
  rw [component1_0 J]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow] <;> ring)

theorem reduced1 {J:ℚ} (H:0≤J):term1 J=num1 J/den1 J:=by
  rw [raw1]
  have N:rawNum1 J=num1 J*cancel1 J:=by unfold rawNum1 num1 cancel1;ring
  have D:rawDen1 J=den1 J*cancel1 J:=by unfold rawDen1 den1 cancel1;ring
  have C:cancel1 J≠0:=by unfold cancel1;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear1 {J:ℚ} (H:0≤J):den J*term1 J=num1 J*factor1 J:=by
  rw [reduced1 H]
  have E:den J=den1 J*factor1 J:=by unfold den den1 factor1;ring
  have P:0<den1 J:=by unfold den1;positivity
  rw [E]
  calc
    _=factor1 J*((num1 J/den1 J)*den1 J):=by ring
    _=num1 J*factor1 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear1
end
end AdS4CFT3.MellinOddRRAllOddFourthShellData
