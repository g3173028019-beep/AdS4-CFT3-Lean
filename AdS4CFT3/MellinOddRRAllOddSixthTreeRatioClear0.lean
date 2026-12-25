import AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
/-! Independent original tree-square contribution of charge 3. -/
namespace AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw0 (J:ℚ):term0 J=rawNum0 J/rawDen0 J:=by
  unfold term0 rawNum0 rawDen0 MellinOddKKFifthRadialChargeThreePrimaryData.gain       MellinOddRRAllOddSixthTreeNorm0.N
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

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
end AdS4CFT3.MellinOddRRAllOddSixthTreeRatioData
