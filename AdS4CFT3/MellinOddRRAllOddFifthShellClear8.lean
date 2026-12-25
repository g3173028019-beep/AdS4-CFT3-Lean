import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 8. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw8 (J:ℚ):term8 J=rawNum8 J/rawDen8 J:=by
  unfold term8 rawNum8 rawDen8 ancestor
  rw [shape_frac,older_frac _ 1 (by decide),wave_frac _ 1 2 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced8 {J:ℚ} (H:0≤J):term8 J=num8 J/den8 J:=by
  rw [raw8]
  have N:rawNum8 J=num8 J*cancel8 J:=by
    unfold rawNum8 num8 cancel8 shapeNum olderNum waveNum d1Num w12Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen8 J=den8 J*cancel8 J:=by
    unfold rawDen8 den8 cancel8 shapeDen olderDen waveDen d1Den w12Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel8 J≠0:=by unfold cancel8;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear8 {J:ℚ} (H:0≤J):den J*term8 J=num8 J*factor8 J:=by
  rw [reduced8 H]
  have E:den J=den8 J*factor8 J:=by unfold den den8 factor8;ring
  have P:0<den8 J:=by unfold den8;positivity
  rw [E]
  calc
    _=factor8 J*((num8 J/den8 J)*den8 J):=by ring
    _=num8 J*factor8 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear8
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
