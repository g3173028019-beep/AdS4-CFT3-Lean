import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
/-! Independent original tree-square contribution of charge 13. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
open MellinOddRRAllOddSeventhTreeLeading (L₁₅)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  unfold term5 rawNum5 rawDen5
  simp only [published, L, L₇, L₉, L₁₁, L₁₃, MellinOddRRAllOddSeventhTreeNorm5.N]
  simp only [show (3:ℚ)*(J+2)=3*J+6 by ring, show (5:ℚ)*(J+3)=5*J+15 by ring,
    show (7:ℚ)*(J+4)=7*J+28 by ring, show (9:ℚ)*(J+5)=9*J+45 by ring,
    show (11:ℚ)*(J+6)=11*J+66 by ring, show (13:ℚ)*(J+7)=13*J+91 by ring]
  norm_num
  simp only [show (2*J+3)*13=26*J+39 by ring, show 13+2*J+1=2*J+14 by ring,
    show (26:ℚ)+2*J+7=2*J+33 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by unfold rawNum5 num5 cancel5;ring
  have D:rawDen5 J=den5 J*cancel5 J:=by unfold rawDen5 den5 cancel5;ring
  have C:cancel5 J≠0:=by unfold cancel5;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear5 {J:ℚ} (H:0≤J):den J*term5 J=num5 J*factor5 J:=by
  rw [reduced5 H]
  have E:den J=den5 J*factor5 J:=by unfold den den5 factor5;ring
  have P:0<den5 J:=by unfold den5;positivity
  rw [E]
  calc
    _=factor5 J*((num5 J/den5 J)*den5 J):=by ring
    _=num5 J*factor5 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear5
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
