import AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
/-! Exact independent τ15 charge channel 3. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
open MellinOddRRAllOddFifthTreeNormRatios (N₀ N₁ N₂ N₃ N₄ L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  unfold term3 rawNum3 rawDen3 L₉ L₇ L published N₃
  norm_num
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced3 {J:ℚ} (H:0≤J):term3 J=num3 J/den3 J:=by
  rw [raw3]
  have N:rawNum3 J=num3 J*cancel3 J:=by unfold rawNum3 num3 cancel3;ring
  have D:rawDen3 J=den3 J*cancel3 J:=by unfold rawDen3 den3 cancel3;ring
  have C:cancel3 J≠0:=by unfold cancel3;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear3 {J:ℚ} (H:0≤J):den J*term3 J=num3 J*factor3 J:=by
  rw [reduced3 H]
  have E:den J=den3 J*factor3 J:=by unfold den den3 factor3;ring
  have P:0<den3 J:=by unfold den3;positivity
  rw [E]
  calc
    _=factor3 J*((num3 J/den3 J)*den3 J):=by ring
    _=num3 J*factor3 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear3
end
end AdS4CFT3.MellinOddRRAllOddFifthTreeRatioData
