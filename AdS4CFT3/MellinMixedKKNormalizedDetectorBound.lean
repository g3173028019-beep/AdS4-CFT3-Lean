import AdS4CFT3.MellinMixedKKDetectorNormalization
/-!
# A 0.644%-of-total bound even after normalizing the finite CFT estimator

Restoring the actual phase factor gives an exact continuum three-jet
mass 1−B, where B=65536/(18000π)−461/400. The measured quadratic
corrections add at most B already for m≥12. Thus the finite estimator
has total mass in [1−B,1], and *both* it and the independent unit-mass
11D density dominate the same positive baseline after normalization.
Their probabilities for any measurable detector in [0,1] can therefore
differ by at most B<0.00644. This is not a uniform relative error of
tiny bins or a measurement of the missing interior CFT rows.
-/
namespace AdS4CFT3.MellinMixedKKNormalizedDetectorBound
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKPhysicalDetectors (Response observe response_band)
open MellinMixedKKPhysicalChargeDensity
open MellinMixedKKIntegratedPhaseWeight
open MellinMixedKKDetectorNormalization
open MellinOddKKEdgeCalibratedJets (calibrated δ₁ δ₂ physical_three)
open MellinMixedKKInwardJets (jet h)
noncomputable section

def w₁:ℝ:=(1575*π-4096)/(1800*π)
def w₂:ℝ:=(5355*π-16384)/(3600*π)
def total (m:ℕ):ℝ:=∫x in (0:ℝ)..1,predicted (calibrated m) 3 x

theorem positive_weights : 0<w₁ ∧ 0<w₂ := by
  unfold w₁ w₂
  constructor <;> apply div_pos _ (by positivity) <;> linarith [pi_gt_d2]

theorem total_exact (m:ℕ) : total m = 1-opticalResidual + w₁*δ₁ m+w₂*δ₂ m := by
  have E:=jet_residual
  unfold total
  rw [integrated_quadratic (calibrated m)]
  rw [integrated_quadratic jet] at E
  obtain ⟨a,b,c⟩:=first_phase
  obtain ⟨j,k,l⟩:=physical_three m
  rw [a,b,c,j,k,l]
  rw [a,b,c] at E
  unfold K w₁ w₂ at *
  rw [←E]
  field_simp [pi_ne_zero];ring

theorem drift_after_twelve {m:ℕ} (hm:12≤m) :
    δ₁ m≤2/81 ∧ δ₂ m≤19033/273375 := by
  have md:(12:ℝ)≤m:=by exact_mod_cast hm
  let z:ℝ:=(m:ℝ)-12
  have zn:0≤z:=sub_nonneg.mpr md
  have e:(m:ℝ)=z+12:=by unfold z;ring
  unfold δ₁ δ₂;rw [e]
  constructor <;> field_simp (disch:=positivity) <;> nlinarith [pow_nonneg zn 3,sq_nonneg z]

theorem drift_budget {m:ℕ} (hm:12≤m) : w₁*δ₁ m+w₂*δ₂ m≤opticalResidual := by
  obtain ⟨a,b⟩:=drift_after_twelve hm
  have E:=add_le_add (mul_le_mul_of_nonneg_left a positive_weights.1.le)
    (mul_le_mul_of_nonneg_left b positive_weights.2.le)
  apply E.trans
  unfold w₁ w₂ opticalResidual
  field_simp (disch:=positivity)
  linarith [pi_lt_d4]

theorem residual_size : 0<opticalResidual ∧ opticalResidual<161/25000 := by
  unfold opticalResidual
  constructor
  · apply div_pos _ (by positivity);linarith [pi_lt_d4]
  · apply (div_lt_div_iff₀ (by positivity) (by norm_num)).2
    linarith [pi_gt_d6]

theorem total_bounds {m:ℕ} (hm:12≤m) : 1-opticalResidual≤total m ∧ total m≤1 := by
  rw [total_exact]
  have p:=mul_nonneg positive_weights.1.le (MellinOddKKEdgeCalibratedJets.δ₁_pos m).le
  have q:=mul_nonneg positive_weights.2.le (MellinOddKKEdgeCalibratedJets.δ₂_pos m).le
  constructor <;> linarith [drift_budget hm]

theorem total_pos {m:ℕ} (hm:12≤m) : 0<total m:=by
  linarith [(total_bounds hm).1,residual_size.2]

def normalizedPrediction (m:ℕ) (x:ℝ):ℝ:=predicted (calibrated m) 3 x/total m

theorem normalized_integrable (m:ℕ):IntervalIntegrable (normalizedPrediction m) volume 0 1 :=
  ((predicted_cont ..).intervalIntegrable ..).mul_const (total m)⁻¹

theorem predictor_unit {m:ℕ} (hm:12≤m) : (∫x in (0:ℝ)..1,normalizedPrediction m x)=1 := by
  unfold normalizedPrediction;rw [intervalIntegral.integral_div]
  exact div_self (total_pos hm).ne'

theorem baseline_nonneg {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) : 0≤predicted jet 3 x := by
  have s:0≤seriesPart jet 3 x:=by
    unfold seriesPart;apply Finset.sum_nonneg;intro i _
    exact mul_nonneg (pow_nonneg (show 0≤h x from sub_nonneg.mpr hx.2) _) (jet_nonneg i)
  unfold predicted;positivity [K_pos,hx.1,(y_bounds x).1]

theorem common_baseline {m:ℕ} (hm:12≤m) {x:ℝ} (hx:x∈Set.Icc (0:ℝ) 1):
    predicted jet 3 x≤physical x ∧ predicted jet 3 x≤normalizedPrediction m x := by
  have O:=sub_nonneg.mp (pointwise hx 3).1
  have G:= sub_nonneg.mp (MellinMixedKKThreeRowBinBound.positive_bias hx m).1
  have P:0≤predicted (calibrated m) 3 x:=(baseline_nonneg hx).trans G
  refine ⟨O,G.trans ?_⟩
  unfold normalizedPrediction
  exact (le_div_iff₀ (total_pos hm)).2 (mul_le_of_le_one_right P (total_bounds hm).2)

/-- Uniform total-variation (unit detector) bound for two *probability*
distributions. The common positive baseline avoids doubling the error
when restoring unit total to the finite estimator. -/
theorem normalized_detector (F:Response) {m:ℕ} (hm:12≤m) :
    |observe F (normalizedPrediction m) 0 1-observe F physical 0 1|≤opticalResidual := by
  have ci:IntervalIntegrable (predicted jet 3) volume 0 1:=(predicted_cont ..).intervalIntegrable ..
  have P:=response_band F le_rfl zero_le_one le_rfl (physical_integrable 0 1) ci
    (fun _ hx=>sub_nonneg.mpr (common_baseline hm hx).1)
  have Q:=response_band F le_rfl zero_le_one le_rfl (normalized_integrable m) ci
    (fun _ hx=>sub_nonneg.mpr (common_baseline hm hx).2)
  rw [normalized_mass,jet_residual] at P
  rw [predictor_unit hm,jet_residual] at Q
  exact abs_le.mpr ⟨by linarith [P.2,Q.1],by linarith [P.1,Q.2]⟩

theorem probability_event {s:Set ℝ} (hs:MeasurableSet s) {m:ℕ} (hm:12≤m) :
    |observe (MellinMixedKKPhysicalDetectors.selection s hs) (normalizedPrediction m) 0 1-
     observe (MellinMixedKKPhysicalDetectors.selection s hs) physical 0 1|<161/25000 :=
  (normalized_detector _ hm).trans_lt residual_size.2

#print axioms total_exact
#print axioms normalized_detector
#print axioms probability_event
end
end AdS4CFT3.MellinMixedKKNormalizedDetectorBound
