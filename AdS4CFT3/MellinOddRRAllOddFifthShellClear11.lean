import AdS4CFT3.MellinOddRRAllOddFifthShellData
/-! Exact original τ15 RR optical-balance contribution 11. -/
namespace AdS4CFT3.MellinOddRRAllOddFifthShellData
open Finset
open MellinOddRRAllOddSecondShellBalance (shapeShift)
open MellinOddRRAllOddThirdShellData (deltaOne)
open MellinOddRRAllOddFourthShellData (deltaTwo)
open MellinOddKKFourthRadialChargeThreePrimaryData (wave)
open MellinOddKKFourthRadialChargeThreePrimaryParts
noncomputable section

theorem raw11 (J:ℚ):term11 J=rawNum11 J/rawDen11 J:=by
  unfold term11 rawNum11 rawDen11 ancestor
  rw [shape_frac,older_frac _ 2 (by decide),wave_frac _ 2 1 (by decide) (by decide)]
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev] <;> ring)

theorem reduced11 {J:ℚ} (H:0≤J):term11 J=num11 J/den11 J:=by
  rw [raw11]
  have N:rawNum11 J=num11 J*cancel11 J:=by
    unfold rawNum11 num11 cancel11 shapeNum olderNum waveNum MellinOddRRAllOddThirdShellData.num6 w21Num
    norm_num [prod_range_succ] <;> ring
  have D:rawDen11 J=den11 J*cancel11 J:=by
    unfold rawDen11 den11 cancel11 shapeDen olderDen waveDen MellinOddRRAllOddThirdShellData.den6 w21Den
    norm_num [prod_range_succ] <;> ring
  have C:cancel11 J≠0:=by unfold cancel11;positivity
  rw [N,D,mul_div_mul_right _ _ C]

theorem clear11 {J:ℚ} (H:0≤J):den J*term11 J=num11 J*factor11 J:=by
  rw [reduced11 H]
  have E:den J=den11 J*factor11 J:=by unfold den den11 factor11;ring
  have P:0<den11 J:=by unfold den11;positivity
  rw [E]
  calc
    _=factor11 J*((num11 J/den11 J)*den11 J):=by ring
    _=num11 J*factor11 J:=by rw [div_mul_cancel₀ _ P.ne'];ring

#print axioms clear11
end
end AdS4CFT3.MellinOddRRAllOddFifthShellData
