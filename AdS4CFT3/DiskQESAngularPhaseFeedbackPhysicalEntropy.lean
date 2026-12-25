import AdS4CFT3.DiskQESAngularActualPhaseFeedbackQES

/-!
# True physical-z generalized entropy of the non-affine feedback graph

At fixed positive gravitational coupling every genuine
three-coefficient QES feedback graph obeys the true measured
shape, finite-energy and UV trace contract. Its actual
coordinate-z regulated area has the precise renormalized
finite term. The full bulk shape entropy now includes the
measured affine force and symmetric finite-rank Hessian
quadratic functional, rather than evaluating only the
affine entropy along the feedback shape.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff
variable {ι κ : Type*}

theorem phase_affine_source_integrable (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (J : ∀i∈s,InteriorSource (j i)) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    Integrable (fun x=>phaseFiniteAffineForce s n α j x*measuredGraphHeight h x) diskMeasure := by
  have E:(fun x=>phaseFiniteAffineForce s n α j x*measuredGraphHeight h x)=
      fun x=>∑i∈s,phaseTest (n i) (α i) (j i) x*measuredGraphHeight h x:=by
    funext x;unfold phaseFiniteAffineForce phaseTest;rw [Finset.sum_mul]
  rw [E]
  exact integrable_finsetSum s (fun i I=>phase_test_height_integrable (n i) (α i) (J i I) H)

def phaseFeedbackShapeEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (measuredGraphR h) (measuredGraphA h) 1/eps+
    phaseQuadraticBulkEntropy s n α j M F h

def phaseFeedbackPhysicalEntropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-
    2*π/(p*eps)+phaseQuadraticBulkEntropy s n α j M F h

theorem phase_actual_feedback_physical_entropy (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (F : ℝ×ℝ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {eps : ℝ}
    (P : 0<eps):
    Tendsto (phaseFeedbackPhysicalEntropy s n α j M F h eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+phaseFeedbackShapeEntropy s n α j M F h eps)) := by
  obtain ⟨C,C0,B⟩:=H.uvCubic
  have T:=uniform_log_radius_trace (h:=measuredGraphHeight h) C0 B
  have D:=actual_nonradial_physical_finite_part H.measuredHeight T H.finiteQuad
  have A:=(D.div_const eps).add_const (phaseQuadraticBulkEntropy s n α j M F h)
  rw [show (-2*π+fullAreaDefect (measuredGraphR h) (measuredGraphA h) 1)/eps+
       phaseQuadraticBulkEntropy s n α j M F h=
       -2*π/eps+phaseFeedbackShapeEntropy s n α j M F h eps by unfold phaseFeedbackShapeEntropy;ring] at A
  apply A.congr
  intro p;unfold phaseFeedbackPhysicalEntropy;ring

theorem actual_phase_feedback_QES_with_entropy (r : Finset κ) (q : κ→ℕ) (β : κ→ℝ) (f : κ→ℝ→ℝ)
    (I : ∀i∈r,InteriorSource (f i)) (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)):
    ∃k l:ℝ→ℝ→ℝ,PhysicalFiniteGraph k ∧ PhysicalFiniteGraph l ∧
      (∀eps:ℝ,PhysicalFiniteGraph (feedbackGraph (phaseFiniteLeading r q β f) k l eps)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph (phaseFiniteLeading r q β f) k l eps) t φ-
          eps*(phaseFiniteAffineForce r q β f (t,φ)+
            phaseHessianForce s n α j M (feedbackGraph (phaseFiniteLeading r q β f) k l eps) (t,φ)))/eps^3)
          (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,
        Integrable (fun x=>phaseFiniteAffineForce r q β f x*
          measuredGraphHeight (feedbackGraph (phaseFiniteLeading r q β f) k l eps) x) diskMeasure ∧
        Tendsto (phaseFeedbackPhysicalEntropy s n α j M (phaseFiniteAffineForce r q β f)
          (feedbackGraph (phaseFiniteLeading r q β f) k l eps) eps)
          (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+phaseFeedbackShapeEntropy s n α j M (phaseFiniteAffineForce r q β f)
            (feedbackGraph (phaseFiniteLeading r q β f) k l eps) eps))) := by
  obtain ⟨k,l,K,L,P,E,R⟩:=actual_phase_feedback_cubic_QES r q β f I s n α j M J
  refine ⟨k,l,K,L,P,R,?_⟩
  intro eps A
  exact ⟨phase_affine_source_integrable r q β f I (P eps),
    phase_actual_feedback_physical_entropy s n α j M _ (P eps) A⟩

#print axioms phase_actual_feedback_physical_entropy
#print axioms actual_phase_feedback_QES_with_entropy
end AdS4CFT3.DiskQES.Angular
