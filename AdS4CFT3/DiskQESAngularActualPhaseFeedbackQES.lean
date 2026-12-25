import AdS4CFT3.DiskQESAngularPhaseFeedbackShape
import AdS4CFT3.DiskQESNonradialFeedbackGraphCubicLimit

/-!
# Actual nonradial QES through cubic order with finite-rank bulk Hessian

For arbitrary finite real Fourier leading force F and a
prescribed nonlocal finite-rank entropy Hessian K, the physical
leading inverse h solves Lh=F, the genuine second shape k
solves Lk=K h, and the cubic shape l solves
L l=K k−Euler_cubic(h). The actual polynomial physical graph
εh+ε²k+ε³l has finite measured energy and true UV trace, and
the exact state-dependent force F+K(graph) cancels the true
nonlinear geometric Euler residual through order ε³.
The finite-rank Hessian is an explicit bulk-state input;
no assertion is made about a generic unknown-state entropy
Hessian or a global all-order nonlinear extremal surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem phase_feedback_residual_of_coefficients (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)) {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l) (F : ℝ×ℝ→ℝ)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ)
    (A : jacobiPDE h t φ=F (t,φ))
    (B : jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ))
    (C : jacobiPDE l t φ+cubicGraphEuler h t φ=phaseHessianForce s n α j M k (t,φ)):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph h k l eps) t φ-
      eps*(F (t,φ)+phaseHessianForce s n α j M (feedbackGraph h k l eps) (t,φ)))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have E:=feedback_graph_cubic_euler_limit H.jets K.jets L.jets T φ
  rw [A,B,C] at E
  let z:=phaseHessianForce s n α j M k (t,φ)
  let w:=phaseHessianForce s n α j M l (t,φ)
  have X:Tendsto (fun eps:ℝ=>eps) (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:=(X.mul_const w).const_add z
  rw [zero_mul,add_zero] at P
  have Q:=E.sub P
  change Tendsto _ _ (𝓝 (z-z)) at Q
  rw [sub_self] at Q
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with eps V
  have Z:eps≠0:=by simpa using V
  rw [phase_hessian_force_feedback_graph s n α j M J H K L eps]
  unfold z w
  field_simp [Z] <;>ring

theorem actual_phase_feedback_cubic_QES (r : Finset κ) (q : κ→ℕ) (β : κ→ℝ) (f : κ→ℝ→ℝ)
    (I : ∀i∈r,InteriorSource (f i)) (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)):
    ∃k l:ℝ→ℝ→ℝ,PhysicalFiniteGraph k ∧ PhysicalFiniteGraph l ∧
      (∀eps:ℝ,PhysicalFiniteGraph (feedbackGraph (phaseFiniteLeading r q β f) k l eps)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        jacobiPDE k t φ=phaseHessianForce s n α j M (phaseFiniteLeading r q β f) (t,φ) ∧
        jacobiPDE l t φ+cubicGraphEuler (phaseFiniteLeading r q β f) t φ=phaseHessianForce s n α j M k (t,φ)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph (phaseFiniteLeading r q β f) k l eps) t φ-
          eps*(phaseFiniteAffineForce r q β f (t,φ)+
            phaseHessianForce s n α j M (feedbackGraph (phaseFiniteLeading r q β f) k l eps) (t,φ)))/eps^3)
          (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  let h:=phaseFiniteLeading r q β f
  let k:=phaseHessianShape s n α j M h
  let b:=phaseHessianShape s n α j M k
  have H:=phase_finite_leading_physical_graph r q β f I
  have K:=phase_hessian_shape_physical s n α j M h J
  have B:=phase_hessian_shape_physical s n α j M k J
  obtain ⟨g,G,E,R,F⟩:=actual_phase_finite_physical_QES r q β f I
  let l:=sumPhysicalGraph g b
  have L:PhysicalFiniteGraph l:=physical_graph_add G B
  have A (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE h t φ=phaseFiniteAffineForce r q β f (t,φ):=
    phase_leading_jacobi_equation r q β f I T φ
  have U (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ):=
    phase_hessian_shape_jacobi s n α j M h J T φ
  have V (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE l t φ+cubicGraphEuler h t φ=phaseHessianForce s n α j M k (t,φ):=by
    unfold l
    rw [physical_graph_jacobi_add G.jets B.jets T φ]
    have W:=phase_hessian_shape_jacobi s n α j M k J T φ
    change jacobiPDE b t φ=phaseHessianForce s n α j M k (t,φ) at W
    linarith only [W,E t T φ]
  refine ⟨k,l,K,L,fun eps=>physical_feedback_graph H K L eps,fun t T φ=>⟨U t T φ,V t T φ⟩,?_⟩
  intro t T φ
  exact phase_feedback_residual_of_coefficients s n α j M J H K L (phaseFiniteAffineForce r q β f) T φ
    (A t T φ) (U t T φ) (V t T φ)

#print axioms phase_feedback_residual_of_coefficients
#print axioms actual_phase_feedback_cubic_QES
end AdS4CFT3.DiskQES.Angular
