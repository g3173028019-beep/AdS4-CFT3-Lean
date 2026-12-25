import AdS4CFT3.ThermalHairBaldFamilyReference

/-!
# The physical radial index changes across the bald critical temperature

At the original fixed mixed coupling, the horizon radius is tied to the
actual Schwarzschild temperature τ=3R−1/R. We prove that the physical
finite-energy static Hessian is positive definite for τ just above 2,
and has an explicit negative line and index at most one for τ just below.
Thus the ordered and bald Hessians can legitimately be distinguished
at the *same* prescribed subcritical temperature.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBaldThermalGap (μ d : ℝ) := qCritical μ-qCriticalThermal μ (2+d)

lemma qBaldThermalGap_zero (μ : ℝ) : qBaldThermalGap μ 0=0 := by simp [qBaldThermalGap,qCriticalThermal_two]

lemma qBaldThermalGap_jet (μ : ℝ) : HasDerivAt (qBaldThermalGap μ) (qShapeFactor/4) 0 := by
  have J := (vacuum_critical_slope μ).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add 2) (by norm_num)
  apply ((hasDerivAt_const (0:ℝ) (qCritical μ)).fun_sub J).congr_deriv
  unfold qShapeFactor; ring

lemma qBaldThermalGap_limit (μ : ℝ) :
    Tendsto (fun d => qBaldThermalGap μ d/d) (𝓝[≠]0) (𝓝 (qShapeFactor/4)) := by
  simpa only [zero_add,qBaldThermalGap_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    (qBaldThermalGap_jet μ).tendsto_slope_zero

lemma qBaldThermalGap_sign (μ : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[≠]0, (0<qBaldThermalGap μ d ↔ 0<d) ∧ (qBaldThermalGap μ d<0 ↔ d<0) := by
  have P := (qBaldThermalGap_limit μ).eventually (Ioi_mem_nhds (div_pos qShapeFactor_positive (by norm_num : (0:ℝ)<4)))
  filter_upwards [P] with d h
  rcases (div_pos_iff.mp (show 0<qBaldThermalGap μ d/d from h)) with ⟨g,d⟩|⟨g,d⟩
  · exact ⟨iff_of_true g d,iff_of_false (not_lt_of_ge g.le) (not_lt_of_ge d.le)⟩
  · exact ⟨iff_of_false (not_lt_of_ge g.le) (not_lt_of_ge d.le),iff_of_true g d⟩

lemma qBald_above_threshold {μ : ℝ} :
    ∀ᶠ d : ℝ in 𝓝[>]0, qCriticalThermal μ (2+d)<qCritical μ := by
  filter_upwards [(qBaldThermalGap_sign μ).filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with d J p
  exact sub_pos.mp (J.1.mpr p)

lemma qBald_below_threshold {μ : ℝ} :
    ∀ᶠ d : ℝ in 𝓝[>]0, qCritical μ<qCriticalThermal μ (2-d) := by
  have J : Tendsto (fun d : ℝ => -d) (𝓝[>]0) (𝓝[≠]0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have I : Tendsto (fun d : ℝ => d) (𝓝[>]0) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [neg_zero] using I.neg
    · filter_upwards [self_mem_nhdsWithin] with d p using neg_ne_zero.mpr (show 0<d from p).ne'
  filter_upwards [J.eventually (qBaldThermalGap_sign μ),self_mem_nhdsWithin] with d K p
  simpa only [qBaldThermalGap,←sub_eq_add_neg,sub_neg] using K.2.mpr (neg_lt_zero.mpr (show 0<d from p))

def qVacuumHessianForm (μ κ τ α : ℝ) (u : ℝ→ℝ) :=
  qBFRadialForm μ κ α (fun _ => 1) (qSchwF (qVacR τ)) qSchwPotential u

lemma qTemperature_detune {σ : ℝ} : Tendsto (fun d : ℝ => 2+σ*d) (𝓝[>]0) (𝓝 2) := by
  have I : Tendsto id (𝓝[>](0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero,add_zero,id_eq] using (tendsto_const_nhds (x:=(2:ℝ))).add (I.const_mul σ)

theorem actual_bald_above_static_positive {μ : ℝ} (M : 0<μ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι→ℝ},
      Tendsto lo l (𝓝[>](qVacR (2+d))) → Tendsto hi l atTop →
      ∀ {u : ℝ→ℝ} {α β E : ℝ}, QBFQuadraticTrial (qVacR (2+d)) μ u α β →
        Tendsto (fun i => qVacuumHessianForm μ (qCritical μ) (2+d) α u (lo i) (hi i)) l (𝓝 E) →
        0≤E ∧ (E=0 ↔ ∀ r, qVacR (2+d)<r → u r=0) := by
  have V : Tendsto (fun d : ℝ => 2+d) (𝓝[>]0) (𝓝 2) := by simpa using (qTemperature_detune (σ:=1))
  filter_upwards [V.eventually (actual_vacuum_thermal_reference M),V.eventually actual_vacuum_principal_pos,
    qBald_above_threshold (μ:=μ)] with d A P K
  intro ι l _ lo hi L H u α β E T Q
  have J : (qSchwTrace (qVacR (2+d)) μ).response/(qSchwTrace (qVacR (2+d)) μ).source<qCritical μ := by
    rw [qSchwTrace_ratio (qVacR_positive _)]; exact K
  exact ⟨(bf_nonnegative_form_iff_robin A L H).2 J.le u α β E T Q,
    bf_supercritical_zero_iff A T (fun r p => (P r p).ne') J L H Q⟩

/-- The physical C42 vacuum branch, kept below its critical temperature,
has a regular destabilizing direction with finite negative energy;
no independent second negative direction is possible. -/
theorem actual_bald_below_negative_index {μ : ℝ} (M : 0<μ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, ∀ {ι : Type} {l : Filter ι} [NeBot l] {lo hi : ι→ℝ},
      Tendsto lo l (𝓝[>](qVacR (2-d))) → Tendsto hi l atTop →
      (∃ u : ℝ→ℝ, ∃ α β E : ℝ, QBFQuadraticTrial (qVacR (2-d)) μ u α β ∧ E<0 ∧
        Tendsto (fun i => qVacuumHessianForm μ (qCritical μ) (2-d) α u (lo i) (hi i)) l (𝓝 E)) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (S : QBFTrialSpace V ι l (qVacR (2-d)) μ (qCritical μ)
        (fun _ => 1) (qSchwF (qVacR (2-d))) qSchwPotential lo hi),
        (∀ v, v≠0 → S.energy v<0) → Module.finrank ℝ V≤1) := by
  have V : Tendsto (fun d : ℝ => 2-d) (𝓝[>]0) (𝓝 2) := by simpa [sub_eq_add_neg] using (qTemperature_detune (σ:= -1))
  filter_upwards [V.eventually (actual_vacuum_thermal_reference M),qBald_below_threshold (μ:=μ)] with d A K
  intro ι l _ lo hi L H
  have J : qCritical μ<(qSchwTrace (qVacR (2-d)) μ).response/(qSchwTrace (qVacR (2-d)) μ).source := by
    rw [qSchwTrace_ratio (qVacR_positive _)]; exact K
  refine ⟨⟨_,_,_,_,A.test_mode,mul_neg_of_neg_of_pos (sub_neg.mpr J) (sq_pos_of_ne_zero A.source),
    bf_ground_attains_threshold A L H⟩,?_⟩
  intro V _ _ S N; exact bf_negative_index_at_most_one A L H S N

#print axioms actual_bald_above_static_positive
#print axioms actual_bald_below_negative_index
end
end AdS4CFT3.Scalar.Thermal
