import AdS4CFT3.MellinOddKKSixthRadialFrontier
/-! # Dimensionless first-radial amplification over the leading wave
For the sixth shell the high-spin threshold contour remains bounded in
charge, while the neighboring radial wave grows linearly. Cancellation
of their common charge Pochhammer factors leaves a fourth-degree
numerator and cubic denominator. At p=3 and p=47 this is a measured
ratio, without assuming the outstanding radial interpolation nodes. -/
namespace AdS4CFT3.MellinOddKKSixthRadialAmplification
open MellinOddKKSixthTriangle (table spin10 spin12)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (Replays)
def gain (p : ℚ) : ℚ := 7*(p-1)*(p+2)*(p+23)*(23*p+310)/(88*p*(p+22)*(2*p+27))

theorem triangular {p : ℚ} (hp : 1 < p) : spin10 p = gain p * spin12 p := by
  simp only [spin10,spin12,gain]
  field_simp <;> ring

theorem physical_of {p : ℚ} (hp : 1 < p) (h : spectrum p 1 5 = spin10 p) :
    spectrum p 1 5 = gain p * spectrum p 0 6 := by
  rw [h,MellinOddKKSixthSpinTwelveRay.primary hp,triangular hp]
theorem continued (h : Replays table 1 5 80) {p : ℚ} (hp : 1 < p) :
    spectrum p 1 5 = gain p * spectrum p 0 6 :=
  physical_of hp (MellinOddKKSixthRadialFrontier.spectrum_from h hp (by decide) (by decide))
theorem base : spectrum 3 1 5 = gain 3 * spectrum 3 0 6 :=
  physical_of (by norm_num) (MellinOddKKSixthPhysicalSlice.complete 1 5 (by decide))
theorem independent : spectrum 47 1 5 = gain 47 * spectrum 47 0 6 :=
  physical_of (by norm_num) (MellinOddKKFifthCompleteMatch.sixth_held_out 1 5 (by decide))

theorem amplified {p : ℚ} (hp : 3 ≤ p) : 1 < gain p := by
  unfold gain
  apply (lt_div_iff₀ (by positivity)).2
  have ht : 0 ≤ p-3 := by linarith
  let t := p-3
  have e : p=t+3 := by dsimp [t];ring
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  ring_nf
  dsimp [t] at *
  nlinarith [sq_nonneg (p-3),mul_nonneg ht (sq_nonneg (p-3)),sq_nonneg ((p-3)^2)]
#print axioms independent
end AdS4CFT3.MellinOddKKSixthRadialAmplification
