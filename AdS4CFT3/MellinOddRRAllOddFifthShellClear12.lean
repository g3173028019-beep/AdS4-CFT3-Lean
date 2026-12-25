import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 12. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw12 (J:ℚ):term12 J=rawNum12 J/rawDen12 J:=by
  unfold term12 rawNum12 rawDen12 ancestor
  rw [shape_frac,older_frac _ 2 (by decide),wave_frac _ 2 2 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced12 {J:ℚ} (H:0≤J):term12 J=num12 J/den12 J:=by
  rw [raw12]
  have N:rawNum12 J=num12 J*cancel12 J:=by
    unfold rawNum12 num12 cancel12 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w22Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen12 J=den12 J*cancel12 J:=by
    unfold rawDen12 den12 cancel12 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w22Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel12 J≠0:=by unfold cancel12;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear12 {J:ℚ} (H:0≤J):den J*term12 J=num12 J*factor12 J:=by
  rw [reduced12 H]
  have E:den J=den12 J*factor12 J:=by unfold den den12 factor12;ring
  have P:0<den12 J:=by unfold den12;positivity
  rw [E]
  calc
    _=factor12 J*((num12 J/den12 J)*den12 J):=by ring
    _=num12 J*factor12 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear12
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
