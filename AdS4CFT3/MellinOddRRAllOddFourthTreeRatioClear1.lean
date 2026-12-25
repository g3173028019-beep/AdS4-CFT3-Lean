import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
/-! Exact independently evaluated tree channel 1, physical τ13. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
open MellinOddRRAllOddFourthTreeNormRatios (N₀ N₁ N₂ N₃ L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

/-- Direct fraction factorization prior to cancellation. -/
def rawNum1 (J:ℚ):ℚ:=(625/9:ℚ)*((2*(2*J+3))*(12*(2*J+7)*MellinOddRRAllOddChargeFiveSecondTree.quartic J))^2*(1287*(J+5)*(2*J+19)*(2*J+21))
def rawDen1 (J:ℚ):ℚ:=((3*(J+2))*(5*(J+3)*(J+4)*(2*J+3)*(2*J+19)*(2*J+21)))^2*(2560*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+7))
def cancel1 (J:ℚ):ℚ:=72000*(2*J + 3)^2*(2*J + 7)*(2*J + 19)*(2*J + 21)

theorem raw1 (J:ℚ):term1 J=rawNum1 J/rawDen1 J:=by
  unfold term1 rawNum1 rawDen1 MellinOddRRAllOddChargeFiveSecondTree.gain MellinOddRRAllOddChargeFiveSecondTree.quartic L N₁
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced1 {J:ℚ} (H:0≤J):term1 J=num1 J/den1 J:=by
  rw [raw1]
  have N:rawNum1 J=num1 J*cancel1 J:=by unfold rawNum1 num1 cancel1 MellinOddRRAllOddChargeFiveSecondTree.quartic;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
