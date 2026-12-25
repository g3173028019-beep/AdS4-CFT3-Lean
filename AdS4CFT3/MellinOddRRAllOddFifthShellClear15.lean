import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 15. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw15 (J:ℚ):term15 J=rawNum15 J/rawDen15 J:=by
  unfold term15 rawNum15 rawDen15 
  rw [head_frac,tree_frac]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced15 {J:ℚ} (H:0≤J):term15 J=num15 J/den15 J:=by
  rw [raw15]
  have N:rawNum15 J=num15 J*cancel15 J:=by
    unfold rawNum15 num15 cancel15 headNum treeNum
    norm_num [prod_range_succ] <;> ring
  have D:rawDen15 J=den15 J*cancel15 J:=by
    unfold rawDen15 den15 cancel15 headDen treeDen
    norm_num [prod_range_succ] <;> ring
  have C:cancel15 J≠0:=by unfold cancel15;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear15 {J:ℚ} (H:0≤J):den J*term15 J=num15 J*factor15 J:=by
  rw [reduced15 H]
  have E:den J=den15 J*factor15 J:=by unfold den den15 factor15;ring
  have P:0<den15 J:=by unfold den15;positivity
  rw [E]
  calc
    _=factor15 J*((num15 J/den15 J)*den15 J):=by ring
    _=num15 J*factor15 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear15
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
