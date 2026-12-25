import AdS4CFT3.MellinOddKKSixthRadialForecastBand
/-! # Finite normalizations and large-charge intercept of the radial ratio
The primary statement is deliberately applied only to a completed
80-equation source. Smaller subsets remain finite observations. -/
namespace AdS4CFT3.MellinOddKKSixthRadialGainLimit
open Filter
open scoped Topology
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKHigherRowCertificate (Replays)
open MellinOddKKSixthTriangle (table spin12)
open MellinOddKKSixthRadialAmplification (gain continued)
open MellinOddKKSixthRadialForecastBand (line two_term)
theorem threshold_pos {p : ℚ} (hp : 1 < p) : 0 < spectrum p 0 6 := by
  rw [MellinOddKKSixthSpinTwelveRay.primary hp]
  have hp' : 0 < p := by linarith
  unfold spin12
  positivity
theorem primary_ratio (h : Replays table 1 5 80) {p : ℚ} (hp : 1 < p) :
    spectrum p 1 5 / spectrum p 0 6 = gain p := by
  rw [continued h hp]
  field_simp [(threshold_pos hp).ne']
theorem offset : Tendsto (fun p : ℚ => gain p - 161*p/176) atTop (𝓝 (637/352)) := by
  have decay : Tendsto (fun p : ℚ => 21/p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lo := (tendsto_const_nhds (x:=(637/352:ℚ))).sub decay
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℚ)] with p hp
    have H:=(two_term hp).1
    dsimp [line] at H ⊢
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℚ)] with p hp
    have H:=(two_term hp).2
    dsimp [line] at H ⊢
    linarith
theorem primary_asymptotic (h : Replays table 1 5 80) :
    Tendsto (fun p : ℚ => spectrum p 1 5 / spectrum p 0 6 - 161*p/176) atTop (𝓝 (637/352)) := by
  apply offset.congr'
  filter_upwards [eventually_gt_atTop (1:ℚ)] with p hp
  rw [primary_ratio h hp]
#print axioms primary_asymptotic
end AdS4CFT3.MellinOddKKSixthRadialGainLimit
