import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 14. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw14 (J:ℚ):term14 J=rawNum14 J/rawDen14 J:=by
  unfold term14 rawNum14 rawDen14 ancestor
  rw [shape_frac,older_frac _ 3 (by decide),wave_frac _ 3 1 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced14 {J:ℚ} (H:0≤J):term14 J=num14 J/den14 J:=by
  rw [raw14]
  have N:rawNum14 J=num14 J*cancel14 J:=by
    unfold rawNum14 num14 cancel14 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w31Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen14 J=den14 J*cancel14 J:=by
    unfold rawDen14 den14 cancel14 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w31Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel14 J≠0:=by unfold cancel14;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear14 {J:ℚ} (H:0≤J):den J*term14 J=num14 J*factor14 J:=by
  rw [reduced14 H]
  have E:den J=den14 J*factor14 J:=by unfold den den14 factor14;ring
  have P:0<den14 J:=by unfold den14;positivity
  rw [E]
  calc
    _=factor14 J*((num14 J/den14 J)*den14 J):=by ring
    _=num14 J*factor14 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear14
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
