import AdS4CFT3.MellinMixedKKPhysicalChargeBins
import AdS4CFT3.MellinOddKKEdgeCalibratedJets
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# A global physical-bin predictor from the three known CFT edge rows

Using only the normalized outer three rows of a single m≥13 shell,
form its quadratic inward Taylor estimator. For **every physical charge
bin** [a,b] the predicted mixed optical mass differs from the true
normalized 11D mass by at most 16/(525π)<1/100. This is an *absolute*
mass error, not a relative error for each small bin.

This does not prove that the actual finite-shell CFT interior coincides
with that estimator. The independent data here are the archival closed
forms for the outer mixed/contact edge ratios; no conjectured third
subtracted CFT primary enters the certificate.
-/
namespace AdS4CFT3.MellinMixedKKThreeRowBinBound
open Real Finset Set MeasureTheory
open scoped Interval
open MellinOddKKEdgeCalibratedJets
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (y)
open MellinMixedKKPhysicalChargeDensity
open MellinMixedKKPhysicalChargeBins (trueMass estimate)
open MellinMixedKKOpticalBetaRemainder (weight beta)
noncomputable section

/-- Both biases are measured relative to the same continuum quadratic
baseline. Their signs preclude adding their magnitudes in the final error. -/
def baselineBias:ℝ:=16/(525*π)

theorem bias_positive:0<baselineBias:=by unfold baselineBias;positivity

theorem optical_baseline {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) :
    0≤trueMass a b-estimate jet 3 a b ∧
    trueMass a b-estimate jet 3 a b≤baselineBias := by
  have H:=MellinMixedKKPhysicalChargeBins.truncation ha hab hb 3
  refine ⟨H.1,H.2.trans_eq ?_⟩
  rw [MellinMixedKKInwardJets.first_six.2.2.2.1]
  unfold K baselineBias MellinMixedKKOpticalBetaRemainder.fifth
  push_cast;ring

theorem point_bias (m:ℕ) (x:ℝ) :
    predicted (calibrated m) 3 x-predicted jet 3 x =
      y x*(K*δ₁ m*weight 6 1 x+K*δ₂ m*weight 6 2 x) := by
  obtain ⟨a,b,c⟩:=physical_three m
  unfold predicted seriesPart
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,one_mul,pow_one,a,b,c]
  unfold h weight;ring

theorem positive_bias {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) (m:ℕ) :
    0≤predicted (calibrated m) 3 x-predicted jet 3 x ∧
    predicted (calibrated m) 3 x-predicted jet 3 x ≤ K*δ₁ m*weight 6 1 x+K*δ₂ m*weight 6 2 x := by
  rw [point_bias]
  have q:0≤K*δ₁ m*weight 6 1 x+K*δ₂ m*weight 6 2 x:=by
    unfold weight;positivity [K_pos,δ₁_pos m,δ₂_pos m,hx.1,sub_nonneg.mpr hx.2]
  exact ⟨mul_nonneg (y_bounds x).1 q,mul_le_of_le_one_left q (y_bounds x).2⟩

theorem beta_six (j:ℕ):beta 6 j=
    (6/(j+1:ℝ))*(5/(j+2:ℝ))*(4/(j+3:ℝ))*(3/(j+4:ℝ))*(2/(j+5:ℝ))*(1/(j+6:ℝ))*(1/(j+7:ℝ)) := by
  rw [MellinMixedKKOpticalBetaRemainder.recurrence 5,MellinMixedKKOpticalBetaRemainder.recurrence 4,
    MellinMixedKKOpticalBetaRemainder.recurrence 3,MellinMixedKKOpticalBetaRemainder.recurrence 2,
    MellinMixedKKOpticalBetaRemainder.recurrence 1,MellinMixedKKOpticalBetaRemainder.recurrence 0,
    MellinMixedKKOpticalBetaRemainder.zero_row]
  push_cast;ring

theorem beta_cap {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) (j:ℕ) :
    (∫x in a..b,weight 6 j x)≤beta 6 j := by
  have adj (x v z:ℝ): (∫t in x..v,weight 6 j t)+(∫t in v..z,weight 6 j t)=
      ∫t in x..z,weight 6 j t:=intervalIntegral.integral_add_adjacent_intervals
        (MellinMixedKKOpticalBetaRemainder.integrable ..) (MellinMixedKKOpticalBetaRemainder.integrable ..)
  have plus (x z:ℝ) (h0:0≤x) (hz:x≤z) (h1:z≤1):
      0≤∫t in x..z,weight 6 j t := by
    apply intervalIntegral.integral_nonneg hz;intro t ht
    unfold weight;positivity [h0.trans ht.1,sub_nonneg.mpr (ht.2.trans h1)]
  unfold beta
  linarith [adj 0 a b,adj 0 b 1,plus 0 a le_rfl ha (hab.trans hb),plus b 1 (ha.trans hab) hb le_rfl]

theorem measured_baseline {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) (m:ℕ) :
    0≤estimate (calibrated m) 3 a b-estimate jet 3 a b ∧
    estimate (calibrated m) 3 a b-estimate jet 3 a b ≤ K*(δ₁ m/56+δ₂ m/252) := by
  unfold estimate
  rw [←intervalIntegral.integral_sub ((predicted_cont ..).intervalIntegrable ..)
    ((predicted_cont ..).intervalIntegrable ..)]
  refine ⟨intervalIntegral.integral_nonneg hab (fun t ht=>(positive_bias ⟨ha.trans ht.1,ht.2.trans hb⟩ m).1),?_⟩
  let d₁:=K*δ₁ m
  let d₂:=K*δ₂ m
  have p:d₁≥0:=mul_nonneg K_pos.le (δ₁_pos m).le
  have q:d₂≥0:=mul_nonneg K_pos.le (δ₂_pos m).le
  have F:IntervalIntegrable (fun x=>d₁*weight 6 1 x) volume a b:=
    (MellinMixedKKOpticalBetaRemainder.integrable ..).const_mul _
  have G:IntervalIntegrable (fun x=>d₂*weight 6 2 x) volume a b:=
    (MellinMixedKKOpticalBetaRemainder.integrable ..).const_mul _
  have line:=intervalIntegral.integral_mono_on (μ:=volume)
    (f:=fun x=>predicted (calibrated m) 3 x-predicted jet 3 x)
    (g:=fun x=>d₁*weight 6 1 x+d₂*weight 6 2 x) hab
    (((predicted_cont ..).sub (predicted_cont ..)).intervalIntegrable ..) (F.add G)
    (fun x hx=>(positive_bias ⟨ha.trans hx.1,hx.2.trans hb⟩ m).2)
  rw [intervalIntegral.integral_add F G,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at line
  apply line.trans
  have B:=add_le_add (mul_le_mul_of_nonneg_left (beta_cap ha hab hb 1) p)
    (mul_le_mul_of_nonneg_left (beta_cap ha hab hb 2) q)
  rw [beta_six,beta_six] at B
  apply B.trans_eq;dsimp [d₁,d₂];ring

/-- Uniform-in-bin, finite-shell, three-input absolute error certificate. -/
theorem three_row_guarantee {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) {m:ℕ} (hm:13≤m) :
    |estimate (calibrated m) 3 a b-trueMass a b|≤baselineBias := by
  have A:=optical_baseline ha hab hb
  have B:=measured_baseline ha hab hb m
  have E:K*(δ₁ m/56+δ₂ m/252)≤baselineBias := by
    apply (mul_le_mul_of_nonneg_left (budget hm) K_pos.le).trans_eq
    unfold K baselineBias;ring
  exact abs_le.mpr ⟨by linarith [A.2,B.1],by linarith [A.1,B.2]⟩

theorem sub_percent {a b:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤1) {m:ℕ} (hm:13≤m) :
    |estimate (calibrated m) 3 a b-trueMass a b|<1/100 := by
  apply (three_row_guarantee ha hab hb hm).trans_lt
  unfold baselineBias
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
  linarith [pi_gt_d2]

#print axioms three_row_guarantee
#print axioms sub_percent
end
end AdS4CFT3.MellinMixedKKThreeRowBinBound
