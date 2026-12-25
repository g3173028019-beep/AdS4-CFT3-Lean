import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
/-! Exact independent τ15 charge channel 2. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
open MellinOddRRAllOddFifthTreeNormRatios (N₀ N₁ N₂ N₃ N₄ L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw2 (J:ℚ):term2 J=rawNum2 J/rawDen2 J:=by
  unfold term2 rawNum2 rawDen2 MellinOddRRAllOddChargeSevenSecondTree.gain MellinOddRRAllOddChargeSevenSecondTree.quartic L₇ L N₂
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  rw [raw2]
  have N:rawNum2 J=num2 J*cancel2 J:=by unfold rawNum2 num2 cancel2;ring
  have D:rawDen2 J=den2 J*cancel2 J:=by unfold rawDen2 den2 cancel2;ring
  have C:cancel2 J≠0:=by unfold cancel2;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear2 {J:ℚ} (H:0≤J):den J*term2 J=num2 J*factor2 J:=by
  rw [reduced2 H]
  have E:den J=den2 J*factor2 J:=by unfold den den2 factor2;ring
  have P:0<den2 J:=by unfold den2;positivity
  rw [E]
  calc
    _=factor2 J*((num2 J/den2 J)*den2 J):=by ring
    _=num2 J*factor2 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear2
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
