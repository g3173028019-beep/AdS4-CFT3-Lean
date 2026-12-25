import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
/-! Independent original tree-square contribution of charge 11. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
open MellinOddRRAllOddSeventhTreeLeading (L₁₅)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw4 (J:ℚ):term4 J=rawNum4 J/rawDen4 J:=by
  unfold term4 rawNum4 rawDen4
  simp only [MellinOddRRAllOddChargeElevenSecondTree.gain, L, L₇, L₉, L₁₁, MellinOddRRAllOddSeventhTreeNorm4.N]
  simp only [show (3:ℚ)*(J+2)=3*J+6 by ring, show (5:ℚ)*(J+3)=5*J+15 by ring,
    show (7:ℚ)*(J+4)=7*J+28 by ring, show (9:ℚ)*(J+5)=9*J+45 by ring,
    show (11:ℚ)*(J+6)=11*J+66 by ring, show (13:ℚ)*(J+7)=13*J+91 by ring]
  norm_num
  simp only [show (2*J+3)*13=26*J+39 by ring, show 13+2*J+1=2*J+14 by ring,
    show (26:ℚ)+2*J+7=2*J+33 by ring]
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
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
