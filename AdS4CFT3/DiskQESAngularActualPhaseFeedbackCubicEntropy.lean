import AdS4CFT3.DiskQESAngularPhaseFeedbackWeakIdentity

/-!
# Complete actual cubic nonradial QES entropy with a finite-rank Hessian

For an arbitrary finite real Fourier shape force and specified
symmetric finite-rank nonlocal bulk entropy Hessian K, the
actual three-coefficient physical graph εh+ε²k+ε³l satisfies
the true geometric Euler equation through cubic order with
the actual state-dependent entropy source. Its true
physical-z renormalized generalized entropy has the on-shell
shape coefficient
−ε Q(h)+ε² 〈h,Kh〉/2−ε³[Q(k)+P(h)]+o(ε³).
The first feedback shape is the proper physical Green
inverse of the measured Hessian force. The negative Q(k)
term is genuinely present in addition to the full mixed
geometric quartic, with arbitrary angular-phase interference.
Scope: a specified finite-rank quadratic bulk entropy model;
no assertion of a generic unknown-state Hessian or global
all-orders extremal surface.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι κ : Type*}

theorem actual_phase_feedback_optimized_cubic_entropy (r : Finset κ) (q : κ→ℕ) (β : κ→ℝ) (f : κ→ℝ→ℝ)
    (I : ∀i∈r,InteriorSource (f i)) (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ)
    (M : ι→ι→ℝ) (S : ∀i∈s,∀a∈s,M i a=M a i) (J : ∀i∈s,InteriorSource (j i)):
    let h:=phaseFiniteLeading r q β f
    let F:=phaseFiniteAffineForce r q β f
    let k:=phaseHessianShape s n α j M h
    ∃l:ℝ→ℝ→ℝ, PhysicalFiniteGraph k ∧ PhysicalFiniteGraph l ∧
      (∀eps:ℝ,PhysicalFiniteGraph (feedbackGraph h k l eps)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,
        Tendsto (fun eps:ℝ=>(nonlinearGraphEuler (feedbackGraph h k l eps) t φ-
          eps*(F (t,φ)+phaseHessianForce s n α j M (feedbackGraph h k l eps) (t,φ)))/eps^3)
          (𝓝[≠] (0:ℝ)) (𝓝 0)) ∧
      (∀eps>0,Tendsto (phaseFeedbackPhysicalEntropy s n α j M F (feedbackGraph h k l eps) eps)
          (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+phaseFeedbackShapeEntropy s n α j M F
            (feedbackGraph h k l eps) eps))) ∧
      Tendsto (fun eps:ℝ=>(phaseFeedbackShapeEntropy s n α j M F (feedbackGraph h k l eps) eps+
        eps*graphQuadValue h-eps^2*phaseHessianPair s n α j M h h/2)/eps^3)
        (𝓝[>] (0:ℝ)) (𝓝 (-(graphQuadValue k+graphQuarticValue h))) := by
  dsimp only
  let h:=phaseFiniteLeading r q β f
  let F:=phaseFiniteAffineForce r q β f
  let k:=phaseHessianShape s n α j M h
  let b:=phaseHessianShape s n α j M k
  have H:=phase_finite_leading_physical_graph r q β f I
  have K:=phase_hessian_shape_physical s n α j M h J
  have B:=phase_hessian_shape_physical s n α j M k J
  have V:=phase_finite_leading_measured_quartic r q β f I
  obtain ⟨g,G,E,R,P,Z⟩:=actual_phase_finite_optimized_cubic_entropy r q β f I
  let l:=sumPhysicalGraph g b
  have L:PhysicalFiniteGraph l:=physical_graph_add G B
  have I0:=phase_affine_source_integrable r q β f I H
  have IK:=phase_affine_source_integrable r q β f I K
  have IG:=phase_affine_source_integrable r q β f I G
  have IB:=phase_affine_source_integrable r q β f I B
  have IL:=phase_affine_source_integrable r q β f I L
  have W0:2*graphQuadValue h+affineSourceValue F h=0:=phase_finite_leading_stationary r q β f I
  have WG:graphCrossValue h g+affineSourceValue F g=0:=phase_geometric_optimized_weak H G V F W0 Z
  have W1:graphCrossValue h k+affineSourceValue F k=0:=
    phase_leading_cross_weak r q β f I s n α _ (phase_hessian_force_source s n α j M h J)
  have WB:graphCrossValue h b+affineSourceValue F b=0:=
    phase_leading_cross_weak r q β f I s n α _ (phase_hessian_force_source s n α j M k J)
  have W2:graphCrossValue h l+affineSourceValue F l=0:=by
    unfold l;rw [graph_cross_add_right H G B,affine_source_add_graph IG IB];linarith only [WG,WB]
  have WK:2*graphQuadValue k+phaseHessianPair s n α j M h k=0:=
    phase_hessian_shape_self_weak s n α j M S J h
  obtain ⟨C,C0,HC⟩:=phase_finite_leading_quad_bound r q β f I
  obtain ⟨D,D0,HD⟩:=phase_finite_leading_quad_bound s n α _ (phase_hessian_force_source s n α j M h J)
  have A (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE h t φ=F (t,φ):=
    phase_leading_jacobi_equation r q β f I T φ
  have U (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE k t φ=phaseHessianForce s n α j M h (t,φ):=
    phase_hessian_shape_jacobi s n α j M h J T φ
  have V0 (t:ℝ) (T:t∈Ioo (0:ℝ) 1) (φ:ℝ):jacobiPDE l t φ+cubicGraphEuler h t φ=phaseHessianForce s n α j M k (t,φ):=by
    unfold l
    rw [physical_graph_jacobi_add G.jets B.jets T φ]
    have W:=phase_hessian_shape_jacobi s n α j M k J T φ
    change jacobiPDE b t φ=phaseHessianForce s n α j M k (t,φ) at W
    linarith only [W,E t T φ]
  refine ⟨l,K,L,fun eps=>physical_feedback_graph H K L eps,?_,?_,?_⟩
  · intro t T φ
    exact phase_feedback_residual_of_coefficients s n α j M J H K L F T φ (A t T φ) (U t T φ) (V0 t T φ)
  · intro eps P0
    exact phase_actual_feedback_physical_entropy s n α j M F (physical_feedback_graph H K L eps) P0
  · exact phase_feedback_stationary_cubic_coefficient s n α j M S J H K L I0 IK IL C0 D0 HC HD W0 W1 W2 WK

#print axioms actual_phase_feedback_optimized_cubic_entropy
end AdS4CFT3.DiskQES.Angular
