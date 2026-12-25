import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 1 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced1 {J:ℚ} (H:0≤J):term1 J=num1 J/den1 J:=by
  unfold term1 num1 den1 highest
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear1 {J:ℚ} (H:0≤J):den J*term1 J=num1 J*factor1 J:=by
  rw [reduced1 H]
  have E:den J=den1 J*factor1 J:=by unfold den den1 factor1;ring
  have P:0<den1 J:=by unfold den1;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear1
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
