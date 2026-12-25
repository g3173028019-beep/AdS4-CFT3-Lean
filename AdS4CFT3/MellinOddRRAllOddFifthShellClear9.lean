import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 9. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw9 (J:ℚ):term9 J=rawNum9 J/rawDen9 J:=by
  unfold term9 rawNum9 rawDen9 ancestor
  rw [shape_frac,older_frac _ 1 (by decide),wave_frac _ 1 3 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced9 {J:ℚ} (H:0≤J):term9 J=num9 J/den9 J:=by
  rw [raw9]
  have N:rawNum9 J=num9 J*cancel9 J:=by
    unfold rawNum9 num9 cancel9 shapeNum olderNum waveNum d1Num w13Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen9 J=den9 J*cancel9 J:=by
    unfold rawDen9 den9 cancel9 shapeDen olderDen waveDen d1Den w13Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel9 J≠0:=by unfold cancel9;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear9 {J:ℚ} (H:0≤J):den J*term9 J=num9 J*factor9 J:=by
  rw [reduced9 H]
  have E:den J=den9 J*factor9 J:=by unfold den den9 factor9;ring
  have P:0<den9 J:=by unfold den9;positivity
  rw [E]
  calc
    _=factor9 J*((num9 J/den9 J)*den9 J):=by ring
    _=num9 J*factor9 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear9
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
