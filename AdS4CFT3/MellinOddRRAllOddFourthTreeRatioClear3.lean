import AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
/-! Exact independently evaluated tree channel 3, physical τ13. -/
namespace AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
open MellinOddRRAllOddFourthTreeNormRatios (N₀ N₁ N₂ N₃ L₉)
open MellinOddRRAllOddThirdTreeNormRatios (L₇)
open MellinOddRRAllOddTreeNormRatios (L)
open MellinOddKKFirstRadialPublishedFactor (published)
noncomputable section

/-- Direct fraction factorization prior to cancellation. -/
def rawNum3 (J:ℚ):ℚ:=(99225:ℚ)*((((2*(2*J+3))*3*(2*J+5))*4*(2*J+7))*(1))^2*(1486485*(J+5))
def rawDen3 (J:ℚ):ℚ:=((((3*(J+2))*(5*(J+3)))*(7*(J+4)))*(1))^2*(512*(J+8)*(J+9)*(J+10)*(J+11)*(2*J+3)*(2*J+5)*(2*J+7))
def cancel3 (J:ℚ):ℚ:=705600*(2*J + 3)*(2*J + 5)*(2*J + 7)

theorem raw3 (J:ℚ):term3 J=rawNum3 J/rawDen3 J:=by
  unfold term3 rawNum3 rawDen3 L₉ L₇ L N₃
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
end AdS4CFT3.MellinOddRRAllOddFourthTreeRatioData
