import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 4 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced4 {J:ℚ} (H:0≤J):term4 J=num4 J/den4 J:=by
  unfold term4 num4 den4 deltaOne X
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear4 {J:ℚ} (H:0≤J):den J*term4 J=num4 J*factor4 J:=by
  rw [reduced4 H]
  have E:den J=den4 J*factor4 J:=by unfold den den4 factor4;ring
  have P:0<den4 J:=by unfold den4;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear4
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
