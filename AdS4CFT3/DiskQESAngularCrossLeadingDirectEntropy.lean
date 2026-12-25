import AdS4CFT3.DiskQESAngularCrossReferenceEntropyStability
import AdS4CFT3.DiskQESAngularDirectStateEntropyStability

/-!
# True direct generalized entropy difference across different leading states
Two actual genuine nonuniform infinite-mode disk solutions
have different affine sources and hence different geometry.
Under each actual initial source angular regularity and a
common physical bounded quadratic-density ball, their full
second and third QES feedback shapes include the genuine
changing nonlinear geometric source. Their true direct
physical-z entropy difference has a finite limit, with
the universal same-radius divergence canceled and the
proved leading-source feedback gain controlling its size.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_cross_leading_direct_entropy_stability {n m : ℕ→ℕ} {j k : ℕ→ℝ→ℝ}
    {a b c C a' b' c' C' : ℝ} {M N : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (E : CommonSupportFourierData m k a' b' c' C' N)
    (α β : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (R : OrthogonalPhaseFamily m β)
    (S : Summable (fun i=>(n i:ℝ)*M i)) (S' : Summable (fun i=>(m i:ℝ)*N i))
    {B : ℝ} (B0 : 0≤B)
    (D0 : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR (infiniteClosedGraph n α j))
      (measuredGraphA (infiniteClosedGraph n α j)) x≤B)
    (E0 : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR (infiniteClosedGraph m β k))
      (measuredGraphA (infiniteClosedGraph m β k)) x≤B)
    (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (Z : 0<eps):
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let G:=infinite_closed_graph_physical E.smooth β R
    let Q:=infinite_closed_graph_circle_periodic m β k
    let F:=infiniteForceL2 D.smooth α
    let J:=infiniteForceL2 E.smooth β
    let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D0 K T) eps
    let v:=periodicFeedbackShape G Q (periodicStateSecondCorrection G Q K) (periodicStateThirdCorrection G Q B0 E0 K T) eps
    let s:=periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy G Q J K T v eps
    let delta:=varyingLeadingFeedbackGain H G B K T eps*‖F-J‖
    ∃g h:ℝ×ℝ→ℝ,Measurable g ∧ Measurable h ∧
      g=ᵐ[diskMeasure] (periodicHeightOperator H P u:DiskGradientL2) ∧
      h=ᵐ[diskMeasure] (periodicHeightOperator G Q v:DiskGradientL2) ∧
      Tendsto (fun p:ℝ=>directWeakStateRegulatedEntropy H P F K T u g eps p-
        directWeakStateRegulatedEntropy G Q J K T v h eps p)
        (𝓝[>] (0:ℝ)) (𝓝 s) ∧
      |s|≤crossReferenceFiniteEntropyVariationBound H P G Q F J K T u v eps delta := by
  dsimp only
  let H:=infinite_closed_graph_physical D.smooth α O
  let P:=infinite_closed_graph_circle_periodic n α j
  let G:=infinite_closed_graph_physical E.smooth β R
  let Q:=infinite_closed_graph_circle_periodic m β k
  let F:=infiniteForceL2 D.smooth α
  let J:=infiniteForceL2 E.smooth β
  let u:=periodicFeedbackShape H P (periodicStateSecondCorrection H P K) (periodicStateThirdCorrection H P B0 D0 K T) eps
  let v:=periodicFeedbackShape G Q (periodicStateSecondCorrection G Q K) (periodicStateThirdCorrection G Q B0 E0 K T) eps
  let s:=periodicWeakStateShapeEntropy H P F K T u eps-periodicWeakStateShapeEntropy G Q J K T v eps
  let delta:=varyingLeadingFeedbackGain H G B K T eps*‖F-J‖
  obtain ⟨g,MG,GG,TB₁,R₁⟩:=actual_full_periodic_feedback_direct_entropy D α O S K T Z
  obtain ⟨h,MH,HH,TB₂,R₂⟩:=actual_full_periodic_feedback_direct_entropy E β R S' K T Z
  have V:‖u.1-v.1‖≤delta:=(actual_varying_leading_full_feedback_source_stability H P G Q F J
    (periodic_leading_response_height_force D α O) (periodic_leading_response_height_force E β R)
    B0 D0 E0 K T Z.le).1
  have C0:=actual_cross_reference_finite_entropy_stability H P G Q F J K T u v Z V
  refine ⟨g,h,MG,MH,GG,HH,?_,C0⟩
  have L:=R₁.sub R₂
  change Tendsto (fun p:ℝ=>(fullPhysicalArea p g (weakUnweightedR u.1) (weakUnweightedA u.1)/eps-2*π/(p*eps)+
    boundedStateTaylorEntropy F K T (periodicHeightOperator H P u))-
    (fullPhysicalArea p h (weakUnweightedR v.1) (weakUnweightedA v.1)/eps-2*π/(p*eps)+
    boundedStateTaylorEntropy J K T (periodicHeightOperator G Q v))) (𝓝[>] (0:ℝ))
    (𝓝 ((-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
      (-2*π/eps+periodicWeakStateShapeEntropy G Q J K T v eps))) at L
  rw [show (-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)-
    (-2*π/eps+periodicWeakStateShapeEntropy G Q J K T v eps)=s by unfold s;ring] at L
  apply L.congr
  intro p
  unfold directWeakStateRegulatedEntropy
  ring

#print axioms actual_cross_leading_direct_entropy_stability
end AdS4CFT3.DiskQES.Angular
