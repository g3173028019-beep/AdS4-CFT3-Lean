import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
/-! Independent original tree-square contribution of charge 5. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
open MellinOddRRAllOddSeventhTreeLeading (L₁₅)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw1 (J:ℚ):term1 J=rawNum1 J/rawDen1 J:=by
  unfold term1 rawNum1 rawDen1
  simp only [MellinOddKKFifthRadialChargeFivePrimaryData.gain, L, MellinOddRRAllOddSeventhTreeNorm1.N]
  simp only [show (3:ℚ)*(J+2)=3*J+6 by ring, show (5:ℚ)*(J+3)=5*J+15 by ring,
    show (7:ℚ)*(J+4)=7*J+28 by ring, show (9:ℚ)*(J+5)=9*J+45 by ring,
    show (11:ℚ)*(J+6)=11*J+66 by ring, show (13:ℚ)*(J+7)=13*J+91 by ring]
  norm_num
  simp only [show (2*J+3)*13=26*J+39 by ring, show 13+2*J+1=2*J+14 by ring,
    show (26:ℚ)+2*J+7=2*J+33 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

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
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
