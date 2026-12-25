import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 7. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw7 (J:ℚ):term7 J=rawNum7 J/rawDen7 J:=by
  unfold term7 rawNum7 rawDen7 ancestor
  rw [shape_frac,older_frac _ 1 (by decide),wave_frac _ 1 1 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced7 {J:ℚ} (H:0≤J):term7 J=num7 J/den7 J:=by
  rw [raw7]
  have N:rawNum7 J=num7 J*cancel7 J:=by
    unfold rawNum7 num7 cancel7 shapeNum olderNum waveNum d1Num w11Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen7 J=den7 J*cancel7 J:=by
    unfold rawDen7 den7 cancel7 shapeDen olderDen waveDen d1Den w11Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel7 J≠0:=by unfold cancel7;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear7 {J:ℚ} (H:0≤J):den J*term7 J=num7 J*factor7 J:=by
  rw [reduced7 H]
  have E:den J=den7 J*factor7 J:=by unfold den den7 factor7;ring
  have P:0<den7 J:=by unfold den7;positivity
  rw [E]
  calc
    _=factor7 J*((num7 J/den7 J)*den7 J):=by ring
    _=num7 J*factor7 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear7
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
