import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 0 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced0 {J:ℚ} (H:0≤J):term0 J=num0 J/den0 J:=by
  unfold term0 num0 den0 MellinOddRRAllOddThirdRawRatio.ratio MellinOddRRAllOddThirdRawRatio.poly
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear0 {J:ℚ} (H:0≤J):den J*term0 J=num0 J*factor0 J:=by
  rw [reduced0 H]
  have E:den J=den0 J*factor0 J:=by unfold den den0 factor0;ring
  have P:0<den0 J:=by unfold den0;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear0
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
