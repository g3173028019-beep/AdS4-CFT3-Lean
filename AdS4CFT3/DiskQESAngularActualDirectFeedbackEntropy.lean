import AdS4CFT3.DiskQESAngularPeriodicUniformTraceClosure
import AdS4CFT3.DiskQESAngularPeriodicWeakStateOnShellEntropy

/-!
# Direct physical-z finite entropy of the genuine full perturbative state QES
The previously verified second and third periodic weak
feedback vectors use actual bounded state Hessian and
third entropy force, not an arbitrary uncomputed QFT
entropy. Their linear height-force pieces inherit genuine
uniform UV traces from ordinary L² state forces; the
geometric cubic piece inherits its true trace from the
natural extra initial angular source-amplitude
summability. Their actual finite perturbative combination
therefore has an actual measured direct physical-z
renormalized entropy. This is the actual stationary
three-order feedback shape, not the geometric cubic
correction evaluated alone in a nonzero state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_periodic_state_hessian_uniform_trace {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (K : DiskStateHessian) (u : periodicPhysicalClosure H P):
    PeriodicUniformWeakTrace H P (periodicStateHessian H P K u):=
  periodic_state_force_uniform_trace H P (K (periodicHeightOperator H P u))

theorem actual_periodic_second_feedback_uniform_trace {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) (K : DiskStateHessian):
    PeriodicUniformWeakTrace H P (periodicStateSecondCorrection H P K) := by
  unfold periodicStateSecondCorrection
  simpa only [neg_one_smul] using periodic_uniform_weak_trace_scale H P
    (actual_periodic_state_hessian_uniform_trace H P K (periodicLeadingVector H P)) (-1)

theorem actual_periodic_full_feedback_uniform_trace {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (D : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : Summable (fun i=>(n i:ℝ)*M i))
    (K : DiskStateHessian) (T : DiskStateThirdForce) (eps : ℝ):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
    PeriodicUniformWeakTrace H P (periodicFeedbackShape H P u v eps) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
  have U:PeriodicUniformWeakTrace H P u:=actual_periodic_second_feedback_uniform_trace H P K
  have G:=periodic_geometric_cubic_uniform_trace D α O S
  have K0:=actual_periodic_state_hessian_uniform_trace H P K u
  have T0:=periodic_state_force_uniform_trace H P (T (diskPhysicalHeightL2 H) (diskPhysicalHeightL2 H))
  have V:PeriodicUniformWeakTrace H P v:=by
    unfold v periodicStateThirdCorrection
    have A:=periodic_uniform_weak_trace_add H P G (periodic_uniform_weak_trace_scale H P K0 (-1))
    have Z:=periodic_uniform_weak_trace_add H P A
      (periodic_uniform_weak_trace_scale H P (periodic_uniform_weak_trace_scale H P T0 (1/2)) (-1))
    simpa only [neg_one_smul,←sub_eq_add_neg] using Z
  change PeriodicUniformWeakTrace H P (periodicFeedbackShape H P u v eps)
  unfold periodicFeedbackShape
  exact periodic_uniform_weak_trace_add H P
    (periodic_uniform_weak_trace_add H P (periodic_uniform_weak_trace_scale H P (periodic_physical_leading_uniform_trace H P) eps)
      (periodic_uniform_weak_trace_scale H P U (eps^2))) (periodic_uniform_weak_trace_scale H P V (eps^3))

theorem actual_full_periodic_feedback_direct_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (D : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (S : Summable (fun i=>(n i:ℝ)*M i))
    (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (E : 0<eps):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
    let F:=infiniteForceL2 D.smooth α
    let u:=periodicStateSecondCorrection H P K
    let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
    let z:=periodicFeedbackShape H P u v eps
    ∃g:ℝ×ℝ→ℝ,Measurable g ∧ g=ᵐ[diskMeasure] (periodicHeightOperator H P z:DiskGradientL2) ∧
      (∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤C*t*sqrt t) ∧
      Tendsto (fun p:ℝ=>fullPhysicalArea p g (weakUnweightedR z.1) (weakUnweightedA z.1)/eps-2*π/(p*eps)+
        boundedStateTaylorEntropy F K T (periodicHeightOperator H P z))
        (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+periodicWeakStateShapeEntropy H P F K T z eps)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let F:=infiniteForceL2 D.smooth α
  let u:=periodicStateSecondCorrection H P K
  let v:=periodicStateThirdCorrection H P B (fun x X=>actual_infinite_quad_uniform_bound D α X) K T
  let z:=periodicFeedbackShape H P u v eps
  obtain ⟨g,M,G,C,C0,TB⟩:=actual_periodic_full_feedback_uniform_trace D α O S K T eps
  have L:=direct_weak_measured_physical_finite_part M z.1 C0 TB
  have R: Tendsto (fun p:ℝ=>(fullPhysicalArea p g (weakUnweightedR z.1) (weakUnweightedA z.1)-2*π/p)/eps+
      boundedStateTaylorEntropy F K T (periodicHeightOperator H P z)) (𝓝[>] (0:ℝ))
      (𝓝 ((-2*π+weakPhysicalAreaDefect z.1)/eps+boundedStateTaylorEntropy F K T (periodicHeightOperator H P z))):=
    (L.div_const eps).add_const _
  refine ⟨g,M,G,⟨C,C0,TB⟩,?_⟩
  rw [show (-2*π+weakPhysicalAreaDefect z.1)/eps+boundedStateTaylorEntropy F K T (periodicHeightOperator H P z)=
    -2*π/eps+periodicWeakStateShapeEntropy H P F K T z eps by unfold periodicWeakStateShapeEntropy;ring] at R
  apply R.congr
  intro p
  ring

#print axioms actual_full_periodic_feedback_direct_entropy
end AdS4CFT3.DiskQES.Angular
