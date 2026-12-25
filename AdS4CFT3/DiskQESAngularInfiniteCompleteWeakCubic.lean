import AdS4CFT3.DiskQESAngularPhysicalGradientImage

/-!
# Unique complete cubic weak solution for the genuine infinite shape

The orthogonal projection is the unique solution of the
full closed physical gradient energy variational equation.
The resulting weak correction admits true physical graph
approximants with convergent energy and convergent cubic
residual on every physical test. This is a completed weak
energy-space cubic QES solution for a controlled infinite
source, and not just a finite-mode Galerkin assertion.
Pointwise graph reconstruction and nonlinear strong Euler
regularity remain distinct mathematical tasks.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem cubic_complete_weak_equation_on_closure {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {w : DiskEnergyHilbert} (W : w∈physicalGradientClosure):
    inner ℝ (cubicCompleteWeakCorrection H B0 D) w=inner ℝ (cubicEnergySourceVector H B0 D) w := by
  unfold cubicCompleteWeakCorrection
  rw [physicalGradientClosure.inner_starProjection_left_eq_right,physicalGradientClosure.starProjection_eq_self_iff.mpr W]

theorem cubic_complete_weak_solution_unique {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B)
    {v : DiskEnergyHilbert} (V : v∈physicalGradientClosure)
    (W : ∀w∈physicalGradientClosure,inner ℝ v w=inner ℝ (cubicEnergySourceVector H B0 D) w):
    v=cubicCompleteWeakCorrection H B0 D := by
  let g:=cubicCompleteWeakCorrection H B0 D
  have G:g∈physicalGradientClosure:=(actual_complete_weak_correction H B0 D).1
  have X:v-g∈physicalGradientClosure:=physicalGradientClosure.sub_mem V G
  have K:inner ℝ (v-g) (v-g)=0:=by
    rw [inner_sub_left,W (v-g) X,cubic_complete_weak_equation_on_closure H B0 D X,sub_self]
  have Z:‖v-g‖^2=0:=by rwa [real_inner_self_eq_norm_sq] at K
  have E:‖v-g‖=0:=by nlinarith only [Z,sq_nonneg ‖v-g‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp E)

theorem cubic_complete_weak_actual_approximants {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    let v:=cubicCompleteWeakCorrection H B0 D
    ∃g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h},
      Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v) ∧
      Tendsto (fun n=>graphQuadValue (g n).1) atTop (𝓝 (‖v‖^2/2)) ∧
      (∀k : ℝ→ℝ→ℝ,∀K : PhysicalFiniteGraph k,
        Tendsto (fun n=>graphCrossValue (g n).1 k) atTop (𝓝 (cubicGraphWeakWork h k))) := by
  dsimp only
  let v:=cubicCompleteWeakCorrection H B0 D
  have P:=actual_complete_weak_correction H B0 D
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H P.1
  refine ⟨g,L,?_,?_⟩
  · have E:=(L.norm.pow 2).div_const 2
    apply E.congr
    intro n;rw [disk_energy_norm_exact (g n).2];ring
  · intro k K
    have C:Continuous (fun w:DiskEnergyHilbert=>inner ℝ w (diskEnergyVector K)):=continuous_id.inner continuous_const
    have E:Tendsto (fun w:DiskEnergyHilbert=>inner ℝ w (diskEnergyVector K)) (𝓝 v)
        (𝓝 (inner ℝ v (diskEnergyVector K))):=C.continuousAt.tendsto
    rw [P.2.2 k K] at E
    apply (E.comp L).congr
    intro n;exact disk_energy_inner_exact (g n).2 K

theorem actual_infinite_complete_weak_cubic_solution {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let B:=infinitePhysicalEnergySup a b c M
    ∃v:DiskEnergyHilbert,v∈physicalGradientClosure ∧ ‖v‖^2/2≤B^2*graphQuadValue h ∧
      (∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,inner ℝ v (diskEnergyVector G)=cubicGraphWeakWork h g) ∧
      ∃g : ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h},
        Tendsto (fun n=>diskEnergyVector (g n).2) atTop (𝓝 v) ∧
        Tendsto (fun n=>graphQuadValue (g n).1) atTop (𝓝 (‖v‖^2/2)) ∧
        (∀k : ℝ→ℝ→ℝ,∀K : PhysicalFiniteGraph k,Tendsto (fun n=>graphCrossValue (g n).1 k) atTop
          (𝓝 (cubicGraphWeakWork h k))) := by
  dsimp only
  have H:=infinite_closed_graph_physical D.smooth α O
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  have E:=actual_complete_weak_correction H B (fun x X=>actual_infinite_quad_uniform_bound D α X)
  exact ⟨cubicCompleteWeakCorrection H B _,E.1,E.2.1,E.2.2,
    cubic_complete_weak_actual_approximants H B (fun x X=>actual_infinite_quad_uniform_bound D α X)⟩

#print axioms cubic_complete_weak_solution_unique
#print axioms actual_infinite_complete_weak_cubic_solution
end AdS4CFT3.DiskQES.Angular
