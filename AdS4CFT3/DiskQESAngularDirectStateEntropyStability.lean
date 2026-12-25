import AdS4CFT3.DiskQESAngularWeakGeneralizedEntropyLipschitz
import AdS4CFT3.DiskQESAngularActualDirectFeedbackEntropy

/-!
# Actual difference of physical-cutoff generalized entropies
For two supplied bounded state Taylor inputs on the same
genuine infinite nonuniform leading disk, the corresponding
full periodic feedback heights each exist as actual measured
representatives with the derived uniform conformal trace.
Take the difference of their true physical-z-regulated
generalized entropies at a common cutoff. Its finite limit
exists with the exact universal divergence canceled,
and its size is controlled by the proven full state feedback
variation and the actual nonlinear finite area functional.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def directWeakStateRegulatedEntropy {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    (P : CirclePeriodicGraph h₀) (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (u : periodicPhysicalClosure H P) (g : ℝ×ℝ→ℝ) (eps p : ℝ):ℝ :=
  fullPhysicalArea p g (weakUnweightedR u.1) (weakUnweightedA u.1)/eps+
    boundedStateTaylorEntropy F K T (periodicHeightOperator H P u)

theorem actual_direct_state_entropy_variation {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (D : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : Summable (fun i=>(n i:ℝ)*M i))
    (K L : DiskStateHessian) (T U : DiskStateThirdForce) {eps : ℝ} (E : 0<eps):
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let F:=infiniteForceL2 D.smooth α
    let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K)
      (periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T) eps
    let v:=periodicFeedbackShape H P (periodicStateSecondCorrection H P L)
      (periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) L U) eps
    let C0:=fullStateFeedbackDifferenceBound H K L T U eps
    let s:=periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy H P F L U v eps
    ∃g h:ℝ×ℝ→ℝ,Measurable g ∧ Measurable h ∧
      g=ᵐ[diskMeasure] (periodicHeightOperator H P u:DiskGradientL2) ∧
      h=ᵐ[diskMeasure] (periodicHeightOperator H P v:DiskGradientL2) ∧
      Tendsto (fun p:ℝ=>directWeakStateRegulatedEntropy H P F K T u g eps p-
        directWeakStateRegulatedEntropy H P F L U v h eps p)
        (𝓝[>] (0:ℝ)) (𝓝 s) ∧
      |s|≤weakStateFiniteEntropyVariationBound H P F K L T U u v eps C0 := by
  dsimp only
  let H:=infinite_closed_graph_physical D.smooth α O
  let P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let F:=infiniteForceL2 D.smooth α
  let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K)
    (periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T) eps
  let v:=periodicFeedbackShape H P (periodicStateSecondCorrection H P L)
    (periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) L U) eps
  let C0:=fullStateFeedbackDifferenceBound H K L T U eps
  let s:=periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy H P F L U v eps
  obtain ⟨g,MG,GG,TB₁,R₁⟩:=actual_full_periodic_feedback_direct_entropy D α O S K T E
  obtain ⟨h,MH,HH,TB₂,R₂⟩:=actual_full_periodic_feedback_direct_entropy D α O S L U E
  have E0:‖u-v‖≤C0:=(actual_periodic_full_feedback_stability H P B
    (fun x X=>actual_infinite_quad_uniform_bound D α X) K L T U E.le).1
  have B0:=actual_weak_state_finite_entropy_stability H P F K L T U u v E E0
  have B1:|s|≤weakStateFiniteEntropyVariationBound H P F K L T U u v eps C0:=by
    unfold s
    rwa [show (-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
      (-2*π/eps+periodicWeakStateShapeEntropy H P F L U v eps)=
      periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy H P F L U v eps by ring] at B0
  refine ⟨g,h,MG,MH,GG,HH,?_,B1⟩
  have R:=R₁.sub R₂
  change Tendsto (fun p:ℝ=>(fullPhysicalArea p g (weakUnweightedR u.1) (weakUnweightedA u.1)/eps-
    2*π/(p*eps)+boundedStateTaylorEntropy F K T (periodicHeightOperator H P u))-
    (fullPhysicalArea p h (weakUnweightedR v.1) (weakUnweightedA v.1)/eps-
    2*π/(p*eps)+boundedStateTaylorEntropy F L U (periodicHeightOperator H P v)))
    (𝓝[>] (0:ℝ)) (𝓝 ((-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
    (-2*π/eps+periodicWeakStateShapeEntropy H P F L U v eps))) at R
  rw [show (-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
    (-2*π/eps+periodicWeakStateShapeEntropy H P F L U v eps)=s by unfold s;ring] at R
  apply R.congr
  intro p
  unfold directWeakStateRegulatedEntropy
  ring

#print axioms actual_direct_state_entropy_variation
end AdS4CFT3.DiskQES.Angular
