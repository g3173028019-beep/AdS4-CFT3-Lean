import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
/-! Exact independently evaluated tree channel 0, physical τ13. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
open MellinOddRRAllOddFourthTreeNormRatios (N₀ N₁ N₂ N₃ L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

/-- Direct fraction factorization prior to cancellation. -/
def rawNum0 (J:ℚ):ℚ:=(1:ℚ)*((1)*(8*(2*J^2+24*J+47)*MellinOddRRAllOddChargeThreeThirdTree.quartic J))^2*(429*(J+5)*(2*J+17)*(2*J+19)*(2*J+21))
def rawDen0 (J:ℚ):ℚ:=((1)*((J+2)*(J+3)*(J+4)*(2*J+17)*(2*J+19)*(2*J+21)))^2*(4480*(J+8)*(J+9)*(J+10)*(J+11))
def cancel0 (J:ℚ):ℚ:=64*(2*J + 17)*(2*J + 19)*(2*J + 21)

theorem raw0 (J:ℚ):term0 J=rawNum0 J/rawDen0 J:=by
  unfold term0 rawNum0 rawDen0 MellinOddRRAllOddChargeThreeThirdTree.gain MellinOddRRAllOddChargeThreeThirdTree.quartic N₀
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced0 {J:ℚ} (H:0≤J):term0 J=num0 J/den0 J:=by
  rw [raw0]
  have N:rawNum0 J=num0 J*cancel0 J:=by unfold rawNum0 num0 cancel0 MellinOddRRAllOddChargeThreeThirdTree.quartic;ring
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
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
