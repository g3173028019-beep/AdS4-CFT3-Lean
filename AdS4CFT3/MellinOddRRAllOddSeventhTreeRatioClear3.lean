import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
/-! Independent original tree-square contribution of charge 9. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
open MellinOddRRAllOddSeventhTreeLeading (L₁₅)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  unfold term3 rawNum3 rawDen3
  simp only [MellinOddRRAllOddChargeNineThirdTree.gain, L, L₇, L₉, MellinOddRRAllOddSeventhTreeNorm3.N]
  simp only [show (3:ℚ)*(J+2)=3*J+6 by ring, show (5:ℚ)*(J+3)=5*J+15 by ring,
    show (7:ℚ)*(J+4)=7*J+28 by ring, show (9:ℚ)*(J+5)=9*J+45 by ring,
    show (11:ℚ)*(J+6)=11*J+66 by ring, show (13:ℚ)*(J+7)=13*J+91 by ring]
  norm_num
  simp only [show (2*J+3)*13=26*J+39 by ring, show 13+2*J+1=2*J+14 by ring,
    show (26:ℚ)+2*J+7=2*J+33 by ring]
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
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
