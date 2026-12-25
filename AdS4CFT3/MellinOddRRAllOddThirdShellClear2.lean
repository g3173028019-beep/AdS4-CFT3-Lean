import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 2 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced2 {J:ℚ} (H:0≤J):term2 J=num2 J/den2 J:=by
  unfold term2 num2 den2 shapeShift middle
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear2 {J:ℚ} (H:0≤J):den J*term2 J=num2 J*factor2 J:=by
  rw [reduced2 H]
  have E:den J=den2 J*factor2 J:=by unfold den den2 factor2;ring
  have P:0<den2 J:=by unfold den2;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear2
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
