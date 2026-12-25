import AdS4CFT3.DiskQESAngularPhaseThirdFeedbackShape

/-!
# Actual cubic QES with an explicit third bulk shape derivative

An explicit smooth-state finite-rank symmetric third derivative
changes the cubic shape by the physical Green inverse of
½T(h,h). Along the full nonlinear entropy feedback graph
the measured third force approaches the required leading
quadratic force. The true local geometric Euler remainder
therefore still cancels through ε³ after adding this response.
This extends the quadratic entropy model with a specified
trilinear kernel; it does not posit such a kernel for an
arbitrary unknown QFT state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem phase_third_feedback_residual_of_coefficients (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i))
    {h k l : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (K : PhysicalFiniteGraph k) (L : PhysicalFiniteGraph l)
    (F : ℝ×ℝ→ℝ) {t : ℝ} (X : t∈Ioo (0:ℝ) 1) (φ : ℝ)
    (A : jacobiPDE h t φ=F (t,φ))
    (B : jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ))
    (C : jacobiPDE l t φ+cubicGraphEuler h t φ=phaseHessianForce s n α j M k (t,φ)+
      phaseThirdForce s n α j T h h (t,φ)/2):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph h k l eps) t φ-
      eps*(F (t,φ)+phaseHessianForce s n α j M (feedbackGraph h k l eps) (t,φ)+
        phaseThirdForce s n α j T (feedbackGraph h k l eps) (feedbackGraph h k l eps) (t,φ)/2))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have E:=feedback_graph_cubic_euler_limit H.jets K.jets L.jets X φ
  rw [A,B,C] at E
  let z:=phaseHessianForce s n α j M k (t,φ)
  let w:=phaseHessianForce s n α j M l (t,φ)
  let v:=phaseThirdForce s n α j T h h (t,φ)/2
  have U:Tendsto (fun eps:ℝ=>eps) (𝓝[≠] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have P:=(U.mul_const w).const_add z
  rw [zero_mul,add_zero] at P
  have Q:=(phase_third_force_feedback_limit s n α j T J H K L (t,φ)).div_const 2
  have R:=E.sub (P.add Q)
  change Tendsto _ _ (𝓝 ((z+v)-(z+v))) at R
  rw [sub_self] at R
  apply R.congr'
  filter_upwards [self_mem_nhdsWithin] with eps V
  have O:eps≠0:=by simpa using V
  rw [phase_hessian_force_feedback_graph s n α j M J H K L eps]
  unfold z w
  field_simp [O] <;>ring

theorem actual_phase_third_feedback_cubic_QES (r : Finset κ) (q : κ→ℕ) (β : κ→ℝ) (f : κ→ℝ→ℝ)
    (I : ∀i∈r,InteriorSource (f i)) (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (T : ι→ι→ι→ℝ) (J : ∀i∈s,InteriorSource (j i)):
    let h:=phaseFiniteLeading r q β f
    let F:=phaseFiniteAffineForce r q β f
    ∃k l:ℝ→ℝ→ℝ,PhysicalFiniteGraph k ∧ PhysicalFiniteGraph l ∧
      (∀eps:ℝ,PhysicalFiniteGraph (feedbackGraph h k l eps)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ) ∧
        jacobiPDE l t φ+cubicGraphEuler h t φ=phaseHessianForce s n α j M k (t,φ)+
          phaseThirdForce s n α j T h h (t,φ)/2) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph h k l eps) t φ-
          eps*(F (t,φ)+phaseHessianForce s n α j M (feedbackGraph h k l eps) (t,φ)+
            phaseThirdForce s n α j T (feedbackGraph h k l eps) (feedbackGraph h k l eps) (t,φ)/2))/eps^3)
          (𝓝[≠] (0:ℝ)) (𝓝 0)) := by
  dsimp only
  let h:=phaseFiniteLeading r q β f
  let F:=phaseFiniteAffineForce r q β f
  have H:=phase_finite_leading_physical_graph r q β f I
  obtain ⟨k,l0,K,L0,P,E,R⟩:=actual_phase_feedback_cubic_QES r q β f I s n α j M J
  let c:=phaseThirdShape s n α j T h
  let l:=sumPhysicalGraph l0 c
  have C:=phase_third_shape_physical s n α j T h J
  have L:PhysicalFiniteGraph l:=physical_graph_add L0 C
  have A (t:ℝ) (X:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE h t φ=F (t,φ):=
    phase_leading_jacobi_equation r q β f I X φ
  have B (t:ℝ) (X:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ):=(E t X φ).1
  have Z (t:ℝ) (X:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE l t φ+cubicGraphEuler h t φ=
      phaseHessianForce s n α j M k (t,φ)+phaseThirdForce s n α j T h h (t,φ)/2:=by
    unfold l;rw [physical_graph_jacobi_add L0.jets C.jets X φ]
    have U:=phase_third_shape_jacobi s n α j T h J X φ
    change jacobiPDE c t φ=phaseThirdForce s n α j T h h (t,φ)/2 at U
    linarith only [U,(E t X φ).2]
  refine ⟨k,l,K,L,fun eps=>physical_feedback_graph H K L eps,fun t X φ=>⟨B t X φ,Z t X φ⟩,?_⟩
  intro t X φ
  exact phase_third_feedback_residual_of_coefficients s n α j M T J H K L F X φ (A t X φ) (B t X φ) (Z t X φ)

#print axioms phase_third_feedback_residual_of_coefficients
#print axioms actual_phase_third_feedback_cubic_QES
end AdS4CFT3.DiskQES.Angular
