import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
/-! Exact independent τ15 charge channel 4. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
open MellinOddRRAllOddFifthTreeNormRatios (N₀ N₁ N₂ N₃ N₄ L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw4 (J:ℚ):term4 J=rawNum4 J/rawDen4 J:=by
  unfold term4 rawNum4 rawDen4 L₁₁ L₉ L₇ L N₄
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced4 {J:ℚ} (H:0≤J):term4 J=num4 J/den4 J:=by
  rw [raw4]
  have N:rawNum4 J=num4 J*cancel4 J:=by unfold rawNum4 num4 cancel4;ring
  have D:rawDen4 J=den4 J*cancel4 J:=by unfold rawDen4 den4 cancel4;ring
  have C:cancel4 J≠0:=by unfold cancel4;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear4 {J:ℚ} (H:0≤J):den J*term4 J=num4 J*factor4 J:=by
  rw [reduced4 H]
  have E:den J=den4 J*factor4 J:=by unfold den den4 factor4;ring
  have P:0<den4 J:=by unfold den4;positivity
  rw [E]
  calc
    _=factor4 J*((num4 J/den4 J)*den4 J):=by ring
    _=num4 J*factor4 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear4
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
