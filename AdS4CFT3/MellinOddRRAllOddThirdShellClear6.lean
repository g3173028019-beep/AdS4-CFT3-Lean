import AdS4CFT3.MellinOddRRAllOddThirdShellData
/-! Exact physical contribution 6 to the independent third odd shell. -/
namespace AdS4CFT3.MellinOddRRAllOddThirdShellData
open MellinOddKKFirstRadialPublishedFactor (X Y)
open MellinOddKKSecondRadialHighestWave (highest)
open MellinOddKKSecondRadialMiddleWaveForms (middle)
open MellinOddKKSecondRadialLowestWaveForms (lowest)
open MellinOddRRAllOddSecondShellBalance (shapeShift)
noncomputable section

theorem reduced6 {J:ℚ} (H:0≤J):term6 J=num6 J/den6 J:=by
  unfold term6 num6 den6 MellinOddRRAllOddChargeThreeSecondTree.headRatio MellinOddRRAllOddThirdTreeRatio.ratio MellinOddRRAllOddThirdTreeRatio.poly
  norm_num
  all_goals (simp only [div_eq_mul_inv,mul_inv_rev];field_simp (disch:=first | positivity | linarith);ring_nf)
  all_goals (field_simp (disch:=first | positivity | linarith) <;> ring)

theorem clear6 {J:ℚ} (H:0≤J):den J*term6 J=num6 J*factor6 J:=by
  rw [reduced6 H]
  have E:den J=den6 J*factor6 J:=by unfold den den6 factor6;ring
  have P:0<den6 J:=by unfold den6;positivity
  rw [E]
  field_simp [P.ne'] <;> ring

#print axioms clear6
end
end AdS4CFT3.MellinOddRRAllOddThirdShellData
