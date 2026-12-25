import AdS4CFT3.DiskQESAngularActualDirectFeedbackEntropy

/-!
# Genuine direct physical-z on-shell third entropy coefficient
The actual full periodic feedback shape has its direct
measured physical-z renormalized finite entropy under
the natural stronger initial angular source summability.
The existing exact weak on-shell entropy expansion is
therefore precisely the expansion of these directly
renormalized finite entropies. This removes the previous
need to define the measured full feedback result only as
a truncation-first entropy limit, while retaining all
explicit state L² differentiability assumptions.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_direct_feedback_third_entropy_coefficient {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (S : Summable (fun i=>(n i:ℝ)*M i))
    (K : DiskStateHessian) (T : DiskStateThirdForce)
    (Sym : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let F:=infiniteForceL2 D.smooth α
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
    let z:=diskPhysicalHeightL2 H
    ∃fin : ℝ→ℝ,
      (∀eps>0,let shape:=periodicFeedbackShape H P u v eps
        ∃g:ℝ×ℝ→ℝ,Measurable g ∧ g=ᵐ[diskMeasure] (periodicHeightOperator H P shape:DiskGradientL2) ∧
          Tendsto (fun p:ℝ=>fullPhysicalArea p g (weakUnweightedR shape.1) (weakUnweightedA shape.1)/eps-2*π/(p*eps)+
            boundedStateTaylorEntropy F K T (periodicHeightOperator H P shape))
            (𝓝[>] (0:ℝ)) (𝓝 (fin eps))) ∧
      Tendsto (fun eps:ℝ=>(fin eps+2*π/eps+eps*graphQuadValue h-eps^2*inner ℝ (K z) z/2)/eps^3)
        (𝓝[>] (0:ℝ)) (𝓝 (-(‖u‖^2/2+graphQuarticValue h)+inner ℝ (T z z) z/6)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let F:=infiniteForceL2 D.smooth α
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
  let z:=diskPhysicalHeightL2 H
  let fin:=fun eps=> -2*π/eps+periodicWeakStateShapeEntropy H P F K T (periodicFeedbackShape H P u v eps) eps
  refine ⟨fin,?_,?_⟩
  · intro eps E
    obtain ⟨g,M,G,C,L⟩:=actual_full_periodic_feedback_direct_entropy D α O S K T E
    exact ⟨g,M,G,L⟩
  · have L:=actual_periodic_weak_state_feedback_entropy D α O K T Sym
    apply L.congr
    intro eps
    unfold fin
    ring

#print axioms actual_direct_feedback_third_entropy_coefficient
end AdS4CFT3.DiskQES.Angular
