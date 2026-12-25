import AdS4CFT3.MellinOddKKSixthRadialAmplification
/-! # Two terms in the sixth-shell radial-to-threshold gain
A one-sided rational remainder is known at every finite charge. This
uses the explicit candidate; only the p=3 and p=47 CFT ratios have
been independently measured without closing the separate q=1 ray. -/
namespace AdS4CFT3.MellinOddKKSixthRadialForecastBand
open MellinOddKKSixthRadialAmplification (gain)
def line (p : ℚ) : ℚ := 161*p/176 + 637/352
def gap (p : ℚ) : ℚ := (14651*p^2+225722*p+399280)/(352*p*(p+22)*(2*p+27))
theorem exact_gap {p : ℚ} (hp : 0 < p) : line p-gain p=gap p := by
  unfold line gain gap
  field_simp (disch:=positivity)
  ring
theorem positive {p : ℚ} (hp : 0 < p) : 0 < gap p := by unfold gap;positivity
theorem weighted_bound {p : ℚ} (hp : 0 < p) : p*gap p < 21 := by
  unfold gap
  rw [←mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith [sq_pos_of_pos hp,mul_pos hp (sq_pos_of_pos hp)]
theorem two_term {p : ℚ} (hp : 0 < p) :
    line p - 21/p < gain p ∧ gain p < line p := by
  have E:=exact_gap hp
  have L:=positive hp
  have R:=weighted_bound hp
  have Q : gap p < 21/p :=(lt_div_iff₀ hp).2 (by linarith only [show gap p*p<21 by simpa only [mul_comm] using R])
  constructor <;> linarith
end AdS4CFT3.MellinOddKKSixthRadialForecastBand
