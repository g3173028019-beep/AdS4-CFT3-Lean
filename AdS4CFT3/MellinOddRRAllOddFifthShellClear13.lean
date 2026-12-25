import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 13. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw13 (J:ℚ):term13 J=rawNum13 J/rawDen13 J:=by
  unfold term13 rawNum13 rawDen13 ancestor
  rw [shape_frac,older_frac _ 3 (by decide),wave_frac _ 3 0 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced13 {J:ℚ} (H:0≤J):term13 J=num13 J/den13 J:=by
  rw [raw13]
  have N:rawNum13 J=num13 J*cancel13 J:=by
    unfold rawNum13 num13 cancel13 shapeNum olderNum waveNum MellinOddRRAllOddFourthShellData.num10 w30Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen13 J=den13 J*cancel13 J:=by
    unfold rawDen13 den13 cancel13 shapeDen olderDen waveDen MellinOddRRAllOddFourthShellData.den10 w30Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel13 J≠0:=by unfold cancel13;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear13 {J:ℚ} (H:0≤J):den J*term13 J=num13 J*factor13 J:=by
  rw [reduced13 H]
  have E:den J=den13 J*factor13 J:=by unfold den den13 factor13;ring
  have P:0<den13 J:=by unfold den13;positivity
  rw [E]
  calc
    _=factor13 J*((num13 J/den13 J)*den13 J):=by ring
    _=num13 J*factor13 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear13
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
