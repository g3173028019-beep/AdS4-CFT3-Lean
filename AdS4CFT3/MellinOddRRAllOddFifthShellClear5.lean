import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 5. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw5 (J:ℚ):term5 J=rawNum5 J/rawDen5 J:=by
  unfold term5 rawNum5 rawDen5 ancestor
  rw [shape_frac,older_frac _ 0 (by decide),wave_frac _ 0 4 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced5 {J:ℚ} (H:0≤J):term5 J=num5 J/den5 J:=by
  rw [raw5]
  have N:rawNum5 J=num5 J*cancel5 J:=by
    unfold rawNum5 num5 cancel5 shapeNum olderNum waveNum  w04Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen5 J=den5 J*cancel5 J:=by
    unfold rawDen5 den5 cancel5 shapeDen olderDen waveDen  w04Den
    norm_num [prod_range_succ] <;> ring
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
end AdS4CFT3.MellinOddRRAllOddFifthShellData
