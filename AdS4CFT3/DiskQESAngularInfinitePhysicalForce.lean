import AdS4CFT3.DiskQESAngularInfiniteEnergyConvergence

/-!
# Actual measured force and finite-force convergence

Summable smooth mode amplitudes imply a continuous
clamped source representative. Its finite partial sources
converge pointwise and obey a common bound. The actual
physical source work converges against every fixed finite
energy cubic-trace graph, and against the simultaneous
partial responses. In particular no interchange of an
uncontrolled Fourier series with a disk integral is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance infiniteForceFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def infiniteClosedForce (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (x : ℝ×ℝ) :=
  infiniteAffineForce n α j (infinitePhysicalClamp x.1) x.2

theorem infinite_closed_force_on_chart (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) {t : ℝ}
    (T : t∈Icc (0:ℝ) 1) (φ : ℝ):infiniteClosedForce n α j (t,φ)=infiniteAffineForce n α j t φ := by
  unfold infiniteClosedForce infinitePhysicalClamp;rw [min_eq_right T.2,max_eq_right T.1]

theorem force_mode_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (i : ℕ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    ‖j i t*cos ((n i:ℝ)*φ+α i)‖≤M i := by
  rw [Real.norm_eq_abs,abs_mul]
  exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)).trans
    (H.amplitude_bound i t T)

theorem infinite_closed_force_continuous {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):Continuous (infiniteClosedForce n α j) := by
  let f:=fun i (x:ℝ×ℝ)=>j i (infinitePhysicalClamp x.1)*cos ((n i:ℝ)*x.2+α i)
  have B0:∀i x,‖f i x‖≤M i:=fun i x=>force_mode_bound H α i (infinite_clamp_mem x.1) x.2
  have A:Continuous (fun x:ℝ×ℝ=>infinitePhysicalClamp x.1):=by unfold infinitePhysicalClamp;fun_prop
  have B (i:ℕ):Continuous (fun x:ℝ×ℝ=>cos ((n i:ℝ)*x.2+α i)):=
    continuous_cos.comp ((continuous_const.mul continuous_snd).add continuous_const)
  have C0:∀i,Continuous (f i):=fun i=>((H.uniform.source i).continuous.comp A).mul (B i)
  exact continuous_tsum (f:=f) C0 H.amplitude_summable B0

theorem infinite_closed_force_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (x : ℝ×ℝ):
    ‖infiniteClosedForce n α j x‖≤∑'i,M i := by
  unfold infiniteClosedForce infiniteAffineForce
  have S:Summable (fun i=>‖j i (infinitePhysicalClamp x.1)*cos ((n i:ℝ)*x.2+α i)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>force_mode_bound H α i (infinite_clamp_mem x.1) x.2)
      H.amplitude_summable
  exact (norm_tsum_le_tsum_norm S).trans (S.tsum_le_tsum
    (fun i=>force_mode_bound H α i (infinite_clamp_mem x.1) x.2) H.amplitude_summable)

theorem finite_phase_force_measurable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ):
    Measurable (phaseFiniteAffineForce (Finset.range N) n α j) := by
  unfold phaseFiniteAffineForce
  apply Finset.measurable_sum
  intro i I
  exact (((H.source i).continuous.measurable).comp measurable_fst).mul (measurable_cos.comp
    ((measurable_const.mul measurable_snd).add_const (α i)))

theorem finite_force_uniform_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (N : ℕ) {x : ℝ×ℝ} (X : x.1∈Icc (0:ℝ) 1):
    ‖phaseFiniteAffineForce (Finset.range N) n α j x‖≤∑'i,M i := by
  unfold phaseFiniteAffineForce
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun i _=>force_mode_bound H α i X x.2).trans
    (H.amplitude_summable.sum_le_tsum _ (fun i _=>H.amplitude_nonneg i))

theorem infinite_force_pointwise_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {x : ℝ×ℝ} (X : x.1∈Icc (0:ℝ) 1):
    Tendsto (fun N=>phaseFiniteAffineForce (Finset.range N) n α j x) atTop (𝓝 (infiniteClosedForce n α j x)) := by
  rw [show x=(x.1,x.2) by rfl,infinite_closed_force_on_chart n α j X x.2]
  exact (infinite_fourier_force_summable H α X x.2).hasSum.tendsto_sum_nat

theorem infinite_height_pointwise_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) {x : ℝ×ℝ} (X : x.1∈Icc (0:ℝ) 1):
    Tendsto (fun N=>measuredGraphHeight (physicalFourierPartial n α j N) x) atTop
      (𝓝 (measuredGraphHeight (infiniteClosedGraph n α j) x)) := by
  have S:Summable (fun i=>positiveFourierMode n α j i x):=
    Summable.of_norm_bounded (infinite_fourier_envelope_summable H)
      (fun i=>positive_fourier_mode_uniform_bound H α i ⟨X,mem_univ _⟩)
  unfold measuredGraphHeight
  rw [infinite_closed_graph_on_chart n α j X x.2]
  exact S.hasSum.tendsto_sum_nat

theorem partial_height_uniform_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ) {x : ℝ×ℝ} (X : x.1∈Icc (0:ℝ) 1):
    ‖measuredGraphHeight (physicalFourierPartial n α j N) x‖≤∑'i,infiniteFourierEnvelope n a C i := by
  change ‖∑i∈Finset.range N,positiveFourierMode n α j i x‖≤_
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun i _=>positive_fourier_mode_uniform_bound H α i ⟨X,mem_univ _⟩).trans
    ((infinite_fourier_envelope_summable H).sum_le_tsum _ (fun i _=>
      div_nonneg H.amplitude_nonneg (mul_nonneg H.gap.le (sq_nonneg _))))

theorem infinite_affine_source_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Integrable (fun x=>infiniteClosedForce n α j x*measuredGraphHeight g x) diskMeasure := by
  obtain ⟨D,D0,W⟩:=G.uvCubic
  have A:Measurable (fun x=>infiniteClosedForce n α j x*measuredGraphHeight g x):=
    (infinite_closed_force_continuous H α).measurable.mul G.measuredHeight
  apply (integrable_const ((∑'i,M i)*D)).mono' A.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have T:=Ioo_subset_Icc_self X
  have B:‖measuredGraphHeight g x‖≤D:=by
    rw [Real.norm_eq_abs];exact (W x.1 T x.2).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ T.1 T.2 : x.1^3≤1) D0).trans_eq (mul_one _))
  rw [norm_mul];exact mul_le_mul (infinite_closed_force_bound H α x) B (norm_nonneg _) (tsum_nonneg H.amplitude_nonneg)

theorem infinite_source_value_converges {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g):
    Tendsto (fun N=>affineSourceValue (phaseFiniteAffineForce (Finset.range N) n α j) g) atTop
      (𝓝 (affineSourceValue (infiniteClosedForce n α j) g)) := by
  obtain ⟨D,D0,W⟩:=G.uvCubic
  unfold affineSourceValue
  apply tendsto_integral_filter_of_dominated_convergence (fun _=> (∑'i,M i)*D)
  · exact Eventually.of_forall fun N=>((finite_phase_force_measurable H.uniform α N).mul G.measuredHeight).aestronglyMeasurable
  · exact Eventually.of_forall fun N=>by
      filter_upwards [ae_actual_depth] with x X
      have T:=Ioo_subset_Icc_self X
      have B:‖measuredGraphHeight g x‖≤D:=by
        rw [Real.norm_eq_abs];exact (W x.1 T x.2).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ T.1 T.2 : x.1^3≤1) D0).trans_eq (mul_one _))
      rw [norm_mul];exact mul_le_mul (finite_force_uniform_bound H α N T) B (norm_nonneg _) (tsum_nonneg H.amplitude_nonneg)
  · exact integrable_const _
  · filter_upwards [ae_actual_depth] with x X
    exact (infinite_force_pointwise_limit H α (Ioo_subset_Icc_self X)).mul_const _

theorem infinite_source_work_converges {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):
    Tendsto (fun N=>affineSourceValue (phaseFiniteAffineForce (Finset.range N) n α j) (physicalFourierPartial n α j N)) atTop
      (𝓝 (affineSourceValue (infiniteClosedForce n α j) (infiniteClosedGraph n α j))) := by
  unfold affineSourceValue
  apply tendsto_integral_filter_of_dominated_convergence (fun _=> (∑'i,M i)*(∑'i,infiniteFourierEnvelope n a C i))
  · exact Eventually.of_forall fun N=>((finite_phase_force_measurable H.uniform α N).mul (physical_fourier_partial_contract H.uniform α N).measuredHeight).aestronglyMeasurable
  · exact Eventually.of_forall fun N=>by
      filter_upwards [ae_actual_depth] with x X
      have T:=Ioo_subset_Icc_self X
      rw [norm_mul]
      exact mul_le_mul (finite_force_uniform_bound H α N T) (partial_height_uniform_bound H.uniform α N T)
        (norm_nonneg _) (tsum_nonneg H.amplitude_nonneg)
  · exact integrable_const _
  · filter_upwards [ae_actual_depth] with x X
    exact (infinite_force_pointwise_limit H α (Ioo_subset_Icc_self X)).mul
      (infinite_height_pointwise_limit H.uniform α (Ioo_subset_Icc_self X))

#print axioms infinite_closed_force_continuous
#print axioms infinite_source_work_converges
end AdS4CFT3.DiskQES.Angular
