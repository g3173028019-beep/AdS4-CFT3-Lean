import AdS4CFT3.DiskQESAngularPeriodicWeakStateOnShellEntropy

/-!
# Ordered physical-z finite entropy for bounded weak state feedback

At each fixed positive gravitational coupling, a genuine
periodic weak energy vector has actual periodic physical
graph approximants whose reconstructed heights converge
in L². The exact geometric area and actual supplied
bounded state Taylor entropy are continuous in these
norms. Each approximant has its own true physical-z
renormalized finite part. Removing cutoff first and
then taking the graph approximation yields the unique
actual periodic weak state entropy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff

def physicalStateFeedbackEntropy (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (eps p : ℝ) :=
  fullPhysicalArea p (measuredGraphHeight g) (measuredGraphR g) (measuredGraphA g)/eps-2*π/(p*eps)+
    boundedStateTaylorEntropy F K T (diskPhysicalHeightL2 G)

def actualFiniteStateFeedbackEntropy (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g) (eps : ℝ) :=
  fullAreaDefect (measuredGraphR g) (measuredGraphA g) 1/eps+boundedStateTaylorEntropy F K T (diskPhysicalHeightL2 G)

theorem actual_state_feedback_physical_cutoff {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (P : 0<eps):
    Tendsto (physicalStateFeedbackEntropy F K T G eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualFiniteStateFeedbackEntropy F K T G eps)) := by
  obtain ⟨C,C0,B⟩:=G.uvCubic
  have V:=uniform_log_radius_trace (h:=measuredGraphHeight g) C0 B
  have D:=actual_nonradial_physical_finite_part G.measuredHeight V G.finiteQuad
  have A:=(D.div_const eps).add_const (boundedStateTaylorEntropy F K T (diskPhysicalHeightL2 G))
  rw [show (-2*π+fullAreaDefect (measuredGraphR g) (measuredGraphA g) 1)/eps+
    boundedStateTaylorEntropy F K T (diskPhysicalHeightL2 G)=
    -2*π/eps+actualFiniteStateFeedbackEntropy F K T G eps by unfold actualFiniteStateFeedbackEntropy;ring] at A
  apply A.congr
  intro p;unfold physicalStateFeedbackEntropy;ring

theorem periodic_weak_state_entropy_physical_graph_limit {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (u : periodicPhysicalClosure H P) {eps : ℝ} (E : 0<eps):
    ∃g:ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g ∧ CirclePeriodicGraph g},
      Tendsto (fun k=>diskEnergyVector (g k).2.1) atTop (𝓝 u.1) ∧
      Tendsto (fun k=>diskPhysicalHeightL2 (g k).2.1) atTop (𝓝 (periodicHeightOperator H P u)) ∧
      (∀k,Tendsto (physicalStateFeedbackEntropy F K T (g k).2.1 eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualFiniteStateFeedbackEntropy F K T (g k).2.1 eps))) ∧
      Tendsto (fun k=> -2*π/eps+actualFiniteStateFeedbackEntropy F K T (g k).2.1 eps) atTop
        (𝓝 (-2*π/eps+periodicWeakStateShapeEntropy H P F K T u eps)) := by
  obtain ⟨g,L,A⟩:=periodic_closure_actual_height_approximants H P u.2
  let f:=fun k:ℕ=>(⟨(g k).1,(g k).2.1⟩:{g:ℝ→ℝ→ℝ // PhysicalFiniteGraph g})
  have B: Tendsto (fun k=>diskPhysicalHeightL2 (g k).2.1) atTop (𝓝 (periodicHeightOperator H P u)):=A
  have Z:=(bounded_state_taylor_entropy_continuous F K T).continuousAt.tendsto.comp B
  have V:=((weak_physical_area_actual_approximation f L).div_const eps).add Z
  have W:Tendsto (fun k=>actualFiniteStateFeedbackEntropy F K T (g k).2.1 eps) atTop
      (𝓝 (periodicWeakStateShapeEntropy H P F K T u eps)):=V
  exact ⟨g,L,B,fun k=>actual_state_feedback_physical_cutoff (g k).2.1 F K T E,W.const_add _⟩

#print axioms periodic_weak_state_entropy_physical_graph_limit
end AdS4CFT3.DiskQES.Angular
