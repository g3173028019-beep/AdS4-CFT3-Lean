import AdS4CFT3.DiskQESAngularInfiniteClosedGraph

/-!
# Honest finite physical energy of the infinite Fourier QES response

For an orthogonal real Fourier sequence with summable smooth
source amplitudes, finite physical truncations obey exact
Parseval and the inverse-square energy resolvent estimate.
The convergent true spatial derivative series yields
pointwise convergence of their actual weighted quadratic
density on the open physical disk. Fatou's lemma then
provides actual full measured finite energy for the
clamped infinite graph, with its genuine cubic UV trace
and actual sourced Jacobi PDE. No formal infinite energy
sum or fictitious finite truncation is treated as the limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def physicalFourierPartial (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (N : ℕ) :=
  phaseFiniteGraph (Finset.range N) n α (fun i=>positiveLeadingResponse (n i) (j i))

theorem physical_fourier_partial_contract {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ):
    PhysicalFiniteGraph (physicalFourierPartial n α j N) :=
  phase_finite_physical_graph (Finset.range N) n α j _
    (fun i _=>(actual_positive_leading_mode (H.positive i) (H.source i)).physical)

theorem source_radial_l2_uniform_bound {j : ℝ→ℝ} (J : InteriorSource j) {C : ℝ} (C0 : 0≤C)
    (B : ∀t∈Icc (0:ℝ) 1,|j t|≤C):radialL2Sq j≤C^2 := by
  unfold radialL2Sq
  rw [show C^2=(∫t in (0:ℝ)..1,C^2) by simp]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((J.continuous.pow 2).intervalIntegrable _ _) (intervalIntegrable_const)
  intro t T
  have A:=B t (Ioo_subset_Icc_self T)
  have H:|j t|^2≤C^2:=(sq_le_sq₀ (abs_nonneg _) C0).mpr A
  change j t^2≤C^2
  simpa only [sq_abs] using H

def infiniteEnergyEnvelope (n : ℕ→ℕ) (C : ℝ) :=
  π/8*C^2*(∑'i,1/(n i:ℝ)^2)

theorem physical_fourier_partial_energy_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (N : ℕ):
    graphQuadValue (physicalFourierPartial n α j N)≤ infiniteEnergyEnvelope n C := by
  have A:=positive_finite_orthogonal_resolvent_energy (Finset.range N) n α j
    (fun i _=>H.positive i) O (fun i _=>H.source i)
  have B:(∑i∈Finset.range N,radialL2Sq (j i)/(n i:ℝ)^2)≤
      ∑i∈Finset.range N,C^2*(1/(n i:ℝ)^2):=by
    apply Finset.sum_le_sum;intro i I
    exact (div_le_div_of_nonneg_right (source_radial_l2_uniform_bound (H.source i) H.amplitude_nonneg (H.bounded i))
      (sq_nonneg _)).trans_eq (by ring)
  have D:(∑i∈Finset.range N,C^2*(1/(n i:ℝ)^2))≤C^2*(∑'i,1/(n i:ℝ)^2):=by
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (H.summable_weights.sum_le_tsum _ (fun i _=>one_div_nonneg.mpr (sq_nonneg _))) (sq_nonneg _)
  exact A.trans ((mul_le_mul_of_nonneg_left (B.trans D) (by positivity)).trans_eq (by unfold infiniteEnergyEnvelope;ring))

theorem infinite_physical_partial_derivatives_tendsto {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    Tendsto (fun N=>measuredGraphR (physicalFourierPartial n α j N) x) atTop
      (𝓝 (measuredGraphR (infiniteClosedGraph n α j) x)) ∧
    Tendsto (fun N=>measuredGraphA (physicalFourierPartial n α j N) x) atTop
      (𝓝 (measuredGraphA (infiniteClosedGraph n α j) x)) := by
  obtain ⟨R,A,_,_,_⟩:=infinite_mode_jet_summable H α X x.2
  have U (N:ℕ):∀i∈Finset.range N,radialC2 (positiveLeadingResponse (n i) (j i)):=
    fun i _=>(actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical.equation.jets
  constructor
  · unfold measuredGraphR
    rw [infinite_closed_radial_eq n α j X x.2,infinite_radial_graph_eq H α X x.2]
    apply R.hasSum.tendsto_sum_nat.congr
    intro N;unfold physicalFourierPartial
    rw [phase_finite_graph_radial _ n α _ (U N) X x.2]
    rfl
  · unfold measuredGraphA
    rw [infinite_closed_angular_eq n α j X x.2,infinite_angular_graph_eq H α X x.2]
    apply A.hasSum.tendsto_sum_nat.congr
    intro N;unfold physicalFourierPartial
    rw [phase_finite_graph_angular]
    rfl

theorem infinite_closed_graph_quad_limit_ae {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):
    ∀ᵐx ∂diskMeasure,Tendsto (fun N=>fullQuad (measuredGraphR (physicalFourierPartial n α j N))
      (measuredGraphA (physicalFourierPartial n α j N)) x) atTop
      (𝓝 (fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) x)) := by
  filter_upwards [ae_actual_depth] with x X
  obtain ⟨P,Q⟩:=infinite_physical_partial_derivatives_tendsto H α X
  unfold fullQuad quadratic
  exact (((P.pow 2).const_mul (radialWeight x.1)).add ((Q.pow 2).const_mul (angularWeight x.1))).div_const 2

theorem infinite_closed_graph_measured_jets {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):
    AEMeasurable (measuredGraphR (infiniteClosedGraph n α j)) diskMeasure ∧
    AEMeasurable (measuredGraphA (infiniteClosedGraph n α j)) diskMeasure := by
  have X:∀ᵐx ∂diskMeasure,Tendsto (fun N=>measuredGraphR (physicalFourierPartial n α j N) x)
      atTop (𝓝 (measuredGraphR (infiniteClosedGraph n α j) x)):=by
    filter_upwards [ae_actual_depth] with x X
    exact (infinite_physical_partial_derivatives_tendsto H α X).1
  have Y:∀ᵐx ∂diskMeasure,Tendsto (fun N=>measuredGraphA (physicalFourierPartial n α j N) x)
      atTop (𝓝 (measuredGraphA (infiniteClosedGraph n α j) x)):=by
    filter_upwards [ae_actual_depth] with x X
    exact (infinite_physical_partial_derivatives_tendsto H α X).2
  exact ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun N=>(physical_fourier_partial_contract H.uniform α N).measuredR) X,
    aemeasurable_of_tendsto_metrizable_ae atTop (fun N=>(physical_fourier_partial_contract H.uniform α N).measuredA) Y⟩

theorem infinite_closed_graph_energy_contract {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Integrable (fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j))) diskMeasure ∧
      graphQuadValue (infiniteClosedGraph n α j)≤ infiniteEnergyEnvelope n C := by
  let f:=fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j))
  let g:=fun N=>fullQuad (measuredGraphR (physicalFourierPartial n α j N)) (measuredGraphA (physicalFourierPartial n α j N))
  have I (N:ℕ):Integrable (g N) diskMeasure:=(physical_fourier_partial_contract H.uniform α N).finiteQuad
  have C0:∀N,∫⁻x,‖g N x‖ₑ ∂diskMeasure≤ENNReal.ofReal (infiniteEnergyEnvelope n C):=by
    intro N
    rw [←ofReal_integral_norm_eq_lintegral_eNorm (I N)]
    apply ENNReal.ofReal_le_ofReal
    have E:(∫x,‖g N x‖ ∂diskMeasure)=graphQuadValue (physicalFourierPartial n α j N):=by
      unfold graphQuadValue g;apply integral_congr_ae
      filter_upwards [ae_actual_depth] with x X
      unfold fullQuad
      rw [Real.norm_of_nonneg (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
    rw [E];exact physical_fourier_partial_energy_bound H.uniform α O N
  have D := lintegral_liminf_le' (u:=atTop) (fun N=>(I N).aemeasurable.eNorm)
  have E:(∫⁻x,‖f x‖ₑ ∂diskMeasure)=∫⁻x,liminf (fun N=>‖g N x‖ₑ) atTop ∂diskMeasure:=by
    apply lintegral_congr_ae
    filter_upwards [infinite_closed_graph_quad_limit_ae H α] with x X
    exact X.eNorm.liminf_eq.symm
  have F:∫⁻x,‖f x‖ₑ ∂diskMeasure≤ENNReal.ofReal (infiniteEnergyEnvelope n C):=
    E ▸ D.trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall C0))
  have G:AEStronglyMeasurable f diskMeasure:=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N=>(I N).aestronglyMeasurable) (infinite_closed_graph_quad_limit_ae H α)
  have I0:Integrable f diskMeasure:=⟨G,hasFiniteIntegral_iff_eNorm.mpr (F.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨I0,?_⟩
  have E0:(∫x,‖f x‖ ∂diskMeasure)=graphQuadValue (infiniteClosedGraph n α j):=by
    unfold graphQuadValue f;apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    unfold fullQuad
    rw [Real.norm_of_nonneg (quadratic_nonneg (Ioo_subset_Icc_self X) _ _)]
  rw [←ofReal_integral_norm_eq_lintegral_eNorm I0,E0] at F
  have B0:0≤ infiniteEnergyEnvelope n C:=by
    unfold infiniteEnergyEnvelope
    exact mul_nonneg (by positivity) (tsum_nonneg fun i=>one_div_nonneg.mpr (sq_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff B0).mp F

theorem infinite_closed_graph_energy_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Integrable (fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j))) diskMeasure :=
  (infinite_closed_graph_energy_contract H α O).1


theorem infinite_closed_graph_physical {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    PhysicalFiniteGraph (infiniteClosedGraph n α j) := by
  obtain ⟨R,A⟩:=infinite_closed_graph_measured_jets H α
  refine ⟨infinite_closed_graph_actual_jets H α,infinite_closed_graph_measurable H.uniform α,R,A,
    infinite_closed_graph_energy_integrable H α O,?_⟩
  obtain ⟨D,D0,W⟩:=positive_fourier_response_uniform_cubic_trace H.uniform α
  refine ⟨D,D0,?_⟩
  intro t T φ
  rw [infinite_closed_graph_on_chart n α j T φ]
  exact W (t,φ) ⟨T,mem_univ _⟩

#print axioms physical_fourier_partial_energy_bound
#print axioms infinite_closed_graph_energy_integrable
#print axioms infinite_closed_graph_physical
end AdS4CFT3.DiskQES.Angular
