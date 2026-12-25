import AdS4CFT3.DiskQESAngularFiniteRankMatrixInverse

/-!
# Actual nonradial infinite-source finite-rank linearized QES feedback

Given a genuine physical infinite affine source response and
an explicitly supplied finite-rank state entropy Hessian,
solve its exact linearized feedback equation using the true
matrix of measured Green moments. The resulting graph is
physical, has genuine cubic boundary anchoring, finite
energy and satisfies the full interior Jacobi equation with
the feedback evaluated on THAT graph. This is the Hessian
resummation within the quadratic-area approximation, not a
claim to solve the nonlinear geometrical equation exactly.
-/
noncomputable section
open Real Set Filter MeasureTheory Matrix
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physical_graph_jacobi_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):jacobiPDE (scalePhysicalGraph c h) t φ=c*jacobiPDE h t φ := by
  rw [jacobi_divergence,jacobi_divergence]
  have A:HasDerivAt (fun x=>linearRadial (scalePhysicalGraph c h) x φ)
      (c*deriv (fun x=>linearRadial h x φ) t) t:=by
    apply ((linear_radial_diff H T φ).hasDerivAt.const_mul c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold linearRadial;rw [graph_radial_scale c H X φ];ring
  have B:HasDerivAt (linearAngular (scalePhysicalGraph c h) t) (c*deriv (linearAngular h t) φ) φ:=by
    apply ((linear_angular_diff H T φ).hasDerivAt.const_mul c).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>by unfold linearAngular;rw [graph_angular_scale c H T x];ring
  rw [A.deriv,B.deriv];ring

theorem phase_moment_vector_add (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (J : ∀i,InteriorSource (j i))
    {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g):
    phaseMomentVector n α j (sumPhysicalGraph h g)=phaseMomentVector n α j h+phaseMomentVector n α j g := by
  funext i
  change affineSourceValue (phaseTest (n i) (α i) (j i)) (sumPhysicalGraph h g)=
    affineSourceValue (phaseTest (n i) (α i) (j i)) h+affineSourceValue (phaseTest (n i) (α i) (j i)) g
  exact affine_source_add_graph (phase_test_height_integrable (n i) (α i) (J i) H) (phase_test_height_integrable (n i) (α i) (J i) G)

theorem phase_moment_vector_scale (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (c : ℝ) (h : ℝ→ℝ→ℝ):
    phaseMomentVector n α j (scalePhysicalGraph c h)=c • phaseMomentVector n α j h := by
  funext i
  change phaseMoment (n i) (α i) (j i) (scalePhysicalGraph c h)=c*phaseMoment (n i) (α i) (j i) h
  unfold phaseMoment measuredGraphHeight scalePhysicalGraph
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by ring

theorem phase_hessian_coefficient_matrix (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ) (h : ℝ→ℝ→ℝ):
    phaseHessianCoeff Finset.univ n α j M h=M *ᵥ phaseMomentVector n α j h := rfl

def exactLinearFeedbackGraph (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ)
    (h₀ : ℝ→ℝ→ℝ) (eps : ℝ) :=
  scalePhysicalGraph eps (sumPhysicalGraph h₀ (phaseScaledResponse n α j
    (finiteRankFeedbackCoeff (phaseResponseGram n α j) M (phaseMomentVector n α j h₀) eps)))

theorem exact_linear_feedback_graph_physical (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ)
    (J : ∀i,InteriorSource (j i)) {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (eps : ℝ):
    PhysicalFiniteGraph (exactLinearFeedbackGraph n α j M h₀ eps) :=
  physical_graph_scale eps (physical_graph_add H (phase_scaled_response_physical n α j J _))

theorem exact_linear_feedback_coeff_actual (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ)
    (J : ∀i,InteriorSource (j i)) {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) {eps : ℝ}
    (U : IsUnit (finiteRankFeedbackMatrix (phaseResponseGram n α j) M eps).det):
    finiteRankFeedbackCoeff (phaseResponseGram n α j) M (phaseMomentVector n α j h₀) eps=
      phaseHessianCoeff Finset.univ n α j M (exactLinearFeedbackGraph n α j M h₀ eps) := by
  let c:=finiteRankFeedbackCoeff (phaseResponseGram n α j) M (phaseMomentVector n α j h₀) eps
  have G:=phase_scaled_response_physical n α j J c
  rw [phase_hessian_coefficient_matrix,exactLinearFeedbackGraph,phase_moment_vector_scale,
    phase_moment_vector_add n α j J H G,phase_scaled_response_moments n α j J]
  rw [smul_add]
  exact finite_rank_matrix_coeff_selfconsistent (phaseResponseGram n α j) M (phaseMomentVector n α j h₀) U

theorem actual_linear_feedback_jacobi (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ)
    (J : ∀i,InteriorSource (j i)) {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) {F : ℝ×ℝ→ℝ}
    (L : ∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE h₀ t φ=F (t,φ)) {eps : ℝ}
    (U : IsUnit (finiteRankFeedbackMatrix (phaseResponseGram n α j) M eps).det) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (exactLinearFeedbackGraph n α j M h₀ eps) t φ=eps*(F (t,φ)+
      phaseHessianForce Finset.univ n α j M (exactLinearFeedbackGraph n α j M h₀ eps) (t,φ)) := by
  let c:=finiteRankFeedbackCoeff (phaseResponseGram n α j) M (phaseMomentVector n α j h₀) eps
  let g:=phaseScaledResponse n α j c
  have G:=phase_scaled_response_physical n α j J c
  change jacobiPDE (scalePhysicalGraph eps (sumPhysicalGraph h₀ g)) t φ=_
  rw [physical_graph_jacobi_scale eps (graph_jets_add H.jets G.jets) T φ,physical_graph_jacobi_add H.jets G.jets T φ,L t T φ]
  have E:jacobiPDE g t φ=phaseFiniteAffineForce Finset.univ n α (fun i t=>c i*j i t) (t,φ):=
    phase_scaled_response_jacobi n α j J c T φ
  rw [E]
  have W:=exact_linear_feedback_coeff_actual n α j M J H U
  change c=phaseHessianCoeff Finset.univ n α j M (exactLinearFeedbackGraph n α j M h₀ eps) at W
  rw [W];rfl

theorem actual_infinite_source_exact_linear_feedback {q : ℕ→ℕ} {f : ℕ→ℝ→ℝ} {a C : ℝ} {B : ℕ→ℝ}
    (D : SummableInteriorFourierData q f a C B) (β : ℕ→ℝ) (O : OrthogonalPhaseFamily q β)
    (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (M : Matrix ι ι ℝ) (J : ∀i,InteriorSource (j i)):
    ∀ᶠ eps:ℝ in 𝓝 0,
      let h:=exactLinearFeedbackGraph n α j M (infiniteClosedGraph q β f) eps
      PhysicalFiniteGraph h ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE h t φ=eps*(infiniteClosedForce q β f (t,φ)+
        phaseHessianForce Finset.univ n α j M h (t,φ))) := by
  have H:=infinite_closed_graph_physical D β O
  have L:∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE (infiniteClosedGraph q β f) t φ=infiniteClosedForce q β f (t,φ):=by
    intro t T φ;rw [infinite_closed_force_on_chart q β f (Ioo_subset_Icc_self T) φ]
    exact infinite_closed_graph_jacobi_equation D β T φ
  filter_upwards [finite_rank_matrix_unit_near_zero (phaseResponseGram n α j) M] with eps U
  exact ⟨exact_linear_feedback_graph_physical n α j M J H eps,
    fun t T φ=>actual_linear_feedback_jacobi n α j M J H L U T φ⟩

#print axioms exact_linear_feedback_coeff_actual
#print axioms actual_infinite_source_exact_linear_feedback
end AdS4CFT3.DiskQES.Angular
