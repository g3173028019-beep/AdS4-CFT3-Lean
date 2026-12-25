import AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
/-! Independent original tree-square contribution of charge 15. -/
namespace AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
open MellinOddRRAllOddSeventhTreeLeading (L₁₅)
open MellinOddRRAllOddSixthTreeLeading (L₁₃)
open MellinOddRRAllOddFifthTreeNormRatios (L₁₁)
open MellinOddRRAllOddFourthTreeNormRatios (L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

theorem raw6 (J:ℚ):term6 J=rawNum6 J/rawDen6 J:=by
  unfold term6 rawNum6 rawDen6
  simp only [L, L₇, L₉, L₁₁, L₁₃, L₁₅, MellinOddRRAllOddSeventhTreeNorm6.N]
  simp only [show (3:ℚ)*(J+2)=3*J+6 by ring, show (5:ℚ)*(J+3)=5*J+15 by ring,
    show (7:ℚ)*(J+4)=7*J+28 by ring, show (9:ℚ)*(J+5)=9*J+45 by ring,
    show (11:ℚ)*(J+6)=11*J+66 by ring, show (13:ℚ)*(J+7)=13*J+91 by ring]
  norm_num
  simp only [show (2*J+3)*13=26*J+39 by ring, show 13+2*J+1=2*J+14 by ring,
    show (26:ℚ)+2*J+7=2*J+33 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,←inv_pow,inv_inv]
  ring

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  rw [raw6]
  have N:rawNum6 J=num6 J*cancel6 J:=by unfold rawNum6 num6 cancel6;ring
  have D:rawDen6 J=den6 J*cancel6 J:=by unfold rawDen6 den6 cancel6;ring
  have C:cancel6 J≠0:=by unfold cancel6;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear6 {J:ℚ} (H:0≤J):den J*term6 J=num6 J*factor6 J:=by
  rw [reduced6 H]
  have E:den J=den6 J*factor6 J:=by unfold den den6 factor6;ring
  have P:0<den6 J:=by unfold den6;positivity
  rw [E]
  calc
    _=factor6 J*((num6 J/den6 J)*den6 J):=by ring
    _=num6 J*factor6 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear6
end
end AdS4CFT3.MellinOddRRAllOddSeventhTreeRatioData
