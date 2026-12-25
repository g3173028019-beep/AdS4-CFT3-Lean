import AdS4CFT3.DiskQESAngularInfinitePhysicalEnergy

/-!
# Actual physical tail response and quantitative energy convergence

The tail of a smooth orthogonal real Fourier source is
itself a physical infinite Green response satisfying all
the same true UV, derivative and Jacobi contracts. The
infinite graph equals a finite partial graph plus this
physical tail on the entire physical chart. The proved
Fatou energy estimate applied to shifted data tends to
zero with the summable inverse-square tail.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def infiniteFourierTail (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (N : ℕ) :=
  infiniteClosedGraph (fun i=>n (i+N)) (fun i=>α (i+N)) (fun i=>j (i+N))

theorem shift_uniform_fourier_data {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (N : ℕ):
    UniformInteriorFourierData (fun i=>n (i+N)) (fun i=>j (i+N)) a C :=
  ⟨fun i=>H.positive (i+N),fun i=>H.source (i+N),H.gap,H.amplitude_nonneg,
    fun i=>H.bounded (i+N),fun i=>H.rim_gap (i+N),(summable_nat_add_iff N).mpr H.summable_weights⟩

theorem shift_summable_fourier_data {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (N : ℕ):
    SummableInteriorFourierData (fun i=>n (i+N)) (fun i=>j (i+N)) a C (fun i=>M (i+N)) :=
  ⟨shift_uniform_fourier_data H.uniform N,fun i=>H.amplitude_nonneg (i+N),
    (summable_nat_add_iff N).mpr H.amplitude_summable,fun i=>H.amplitude_bound (i+N)⟩

theorem shift_orthogonal_family {n : ℕ→ℕ} {α : ℕ→ℝ} (O : OrthogonalPhaseFamily n α) (N : ℕ):
    OrthogonalPhaseFamily (fun i=>n (i+N)) (fun i=>α (i+N)) := by
  intro i k E
  exact O (i+N) (k+N) (by omega)

theorem infinite_fourier_tail_physical {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (N : ℕ):
    PhysicalFiniteGraph (infiniteFourierTail n α j N) :=
  infinite_closed_graph_physical (shift_summable_fourier_data H N) (fun i=>α (i+N)) (shift_orthogonal_family O N)

theorem infinite_fourier_tail_energy_bound {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (N : ℕ):
    graphQuadValue (infiniteFourierTail n α j N)≤π/8*C^2*(∑'i,1/(n (i+N):ℝ)^2) :=
  (infinite_closed_graph_energy_contract (shift_summable_fourier_data H N)
    (fun i=>α (i+N)) (shift_orthogonal_family O N)).2

theorem infinite_fourier_chart_decomposition {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    infiniteClosedGraph n α j t φ=physicalFourierPartial n α j N t φ+infiniteFourierTail n α j N t φ := by
  have U:Summable (fun i=>positiveFourierMode n α j i (t,φ)):=
    Summable.of_norm_bounded (infinite_fourier_envelope_summable H)
      (fun i=>positive_fourier_mode_uniform_bound H α i (show (t,φ)∈infinitePhysicalChart from ⟨T,mem_univ _⟩))
  unfold infiniteFourierTail
  rw [infinite_closed_graph_on_chart n α j T φ,infinite_closed_graph_on_chart _ _ _ T φ]
  unfold infinitePhysicalGraph positiveInfiniteLeading physicalFourierPartial phaseFiniteGraph
  exact (U.sum_add_tsum_nat_add N).symm

theorem infinite_fourier_tail_radial_decomposition {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (infiniteClosedGraph n α j) t φ=
      graphRadial (sumPhysicalGraph (physicalFourierPartial n α j N) (infiniteFourierTail n α j N)) t φ := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact infinite_fourier_chart_decomposition H α N (Ioo_subset_Icc_self X) φ

theorem infinite_fourier_tail_angular_decomposition {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ}
    (H : UniformInteriorFourierData n j a C) (α : ℕ→ℝ) (N : ℕ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (infiniteClosedGraph n α j) t φ=
      graphAngular (sumPhysicalGraph (physicalFourierPartial n α j N) (infiniteFourierTail n α j N)) t φ := by
  unfold graphAngular
  rw [show infiniteClosedGraph n α j t=sumPhysicalGraph (physicalFourierPartial n α j N) (infiniteFourierTail n α j N) t from
    funext (infinite_fourier_chart_decomposition H α N (Ioo_subset_Icc_self T))]

theorem infinite_fourier_tail_energy_tendsto_zero {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Tendsto (fun N=>graphQuadValue (infiniteFourierTail n α j N)) atTop (𝓝 0) := by
  let w:=fun i:ℕ=>1/(n i:ℝ)^2
  have S:Summable w:=H.uniform.summable_weights
  have E:(fun N=>∑'i,w (i+N))=fun N=>(∑'i,w i)-(∑i∈Finset.range N,w i):=by
    funext N
    have A:=S.sum_add_tsum_nat_add N
    linarith only [A]
  have A0:Tendsto (fun _ : ℕ=>∑'i,w i) atTop (𝓝 (∑'i,w i)):=tendsto_const_nhds
  have A:=A0.sub S.hasSum.tendsto_sum_nat
  rw [sub_self] at A
  have B:Tendsto (fun N=>∑'i,w (i+N)) atTop (𝓝 0):=by rw [E];exact A
  have C0:=(B.const_mul (π/8*C^2));rw [mul_zero] at C0
  apply squeeze_zero' _ _ C0
  · exact Eventually.of_forall fun N=>integral_nonneg_of_ae (by
      filter_upwards [ae_actual_depth] with x X
      exact quadratic_nonneg (Ioo_subset_Icc_self X) _ _)
  · exact Eventually.of_forall fun N=>infinite_fourier_tail_energy_bound H α O N

#print axioms infinite_fourier_chart_decomposition
#print axioms infinite_fourier_tail_energy_tendsto_zero
end AdS4CFT3.DiskQES.Angular
