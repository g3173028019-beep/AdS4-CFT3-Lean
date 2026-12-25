import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 6. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw6 (J:ℚ):term6 J=rawNum6 J/rawDen6 J:=by
  unfold term6 rawNum6 rawDen6 ancestor
  rw [shape_frac,older_frac _ 1 (by decide),wave_frac _ 1 0 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  rw [raw6]
  have N:rawNum6 J=num6 J*cancel6 J:=by
    unfold rawNum6 num6 cancel6 shapeNum olderNum waveNum d1Num w10Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen6 J=den6 J*cancel6 J:=by
    unfold rawDen6 den6 cancel6 shapeDen olderDen waveDen d1Den w10Den
    norm_num [prod_range_succ] <;> ring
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
end AdS4CFT3.MellinOddRRAllOddFifthShellData
