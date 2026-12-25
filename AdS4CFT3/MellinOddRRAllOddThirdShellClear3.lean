import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 3 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced3 {J:ℚ} (H:0≤J):term3 J=num3 J/den3 J:=by
  unfold term3 num3 den3 shapeShift lowest
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear3 {J:ℚ} (H:0≤J):den J*term3 J=num3 J*factor3 J:=by
  rw [reduced3 H]
  have E:den J=den3 J*factor3 J:=by unfold den den3 factor3;ring
  have P:0<den3 J:=by unfold den3;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear3
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
