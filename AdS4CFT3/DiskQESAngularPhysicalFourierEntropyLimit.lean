import AdS4CFT3.DiskQESAngularPeriodicWeakStateEntropyCutoff

/-!
# Physical entropy along genuine Fourier partial-graph nets
The energy-norm convergence of exact positive-mode Fourier
partial graphs is enough for their literal L² heights and
non-polynomial geometric area to converge. For a supplied
bounded state Hessian/third entropy force this gives true
state entropy convergence. Each graph has its separately
removed actual physical-z cutoff, so the ordered physical
finite parts converge on the same canonical Fourier net.
No claim of interchanging the cutoff and mode limits.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_periodic_physical_height_net_limit {ι : Type*} {l : Filter ι}
    {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {g : ι→ℝ→ℝ→ℝ} (G : ∀i,PhysicalFiniteGraph (g i)) (Q : ∀i,CirclePeriodicGraph (g i))
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    (L : Tendsto (fun i=>diskEnergyVector (G i)) l (𝓝 u)):
    Tendsto (fun i=>diskPhysicalHeightL2 (G i)) l (𝓝 (physicalClosureHeight H
      (periodic_gradient_closure_le H P U))) := by
  let v:=fun i:ι=>(⟨diskEnergyVector (G i),periodic_gradient_mem H P (G i) (Q i)⟩:periodicPhysicalClosure H P)
  let w:periodicPhysicalClosure H P:=⟨u,U⟩
  have A:Tendsto v l (𝓝 w):=tendsto_subtype_rng.mpr L
  have B:=((periodicHeightOperator H P).continuous.continuousAt (x:=w)).tendsto.comp A
  change Tendsto (fun i=>periodicHeightOperator H P (v i)) l (𝓝 (physicalClosureHeight H (periodic_gradient_closure_le H P U))) at B
  apply B.congr
  intro i
  exact periodic_height_operator_actual H P (G i) (Q i)

theorem actual_physical_area_net_limit {ι : Type*} {l : Filter ι}
    {g : ι→ℝ→ℝ→ℝ} (G : ∀i,PhysicalFiniteGraph (g i)) {u : DiskEnergyHilbert}
    (L : Tendsto (fun i=>diskEnergyVector (G i)) l (𝓝 u)):
    Tendsto (fun i=>fullAreaDefect (measuredGraphR (g i)) (measuredGraphA (g i)) 1) l
      (𝓝 (weakPhysicalAreaDefect u)) := by
  apply (weak_physical_area_continuity.continuousAt.tendsto.comp L).congr
  intro i
  exact weak_physical_area_agrees_actual (G i)

theorem actual_periodic_state_entropy_net_limit {ι : Type*} {l : Filter ι}
    {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {g : ι→ℝ→ℝ→ℝ} (G : ∀i,PhysicalFiniteGraph (g i)) (Q : ∀i,CirclePeriodicGraph (g i))
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P)
    (L : Tendsto (fun i=>diskEnergyVector (G i)) l (𝓝 u))
    (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) {eps : ℝ} (E : 0<eps):
    (∀i,Tendsto (physicalStateFeedbackEntropy F K T (G i) eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualFiniteStateFeedbackEntropy F K T (G i) eps))) ∧
    Tendsto (fun i=> -2*π/eps+actualFiniteStateFeedbackEntropy F K T (G i) eps) l
      (𝓝 (-2*π/eps+periodicWeakStateShapeEntropy H P F K T ⟨u,U⟩ eps)) := by
  refine ⟨fun i=>actual_state_feedback_physical_cutoff (G i) F K T E,?_⟩
  have A:=actual_periodic_physical_height_net_limit H P G Q U L
  have B: Tendsto (fun i=>diskPhysicalHeightL2 (G i)) l (𝓝 (periodicHeightOperator H P ⟨u,U⟩)):=A
  have Z:=(bounded_state_taylor_entropy_continuous F K T).continuousAt.tendsto.comp B
  have V:=((actual_physical_area_net_limit G L).div_const eps).add Z
  have W:Tendsto (fun i=>actualFiniteStateFeedbackEntropy F K T (G i) eps) l
      (𝓝 (periodicWeakStateShapeEntropy H P F K T ⟨u,U⟩ eps)):=V
  exact W.const_add _

#print axioms actual_periodic_state_entropy_net_limit
end AdS4CFT3.DiskQES.Angular
