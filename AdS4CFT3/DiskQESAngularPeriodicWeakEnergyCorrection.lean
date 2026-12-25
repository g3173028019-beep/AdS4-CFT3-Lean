import AdS4CFT3.DiskQESAngularInfiniteWeakHeightCorrection

/-!
# The physical circle periodicity constraint in the complete cubic weak problem

The actual finite-energy graph class on the rectangular
physical chart does not by itself impose angular periodic
identification. A genuine disk also has the 2π-periodic
angular circle. Restrict the complete weak correction to
the closed span of actual periodic physical graph gradients.
The original infinite Fourier leading shape is exactly
periodic. The closed periodic energy subspace has genuine
physical periodic approximants, and its orthogonal
projection solves the complete weak cubic equation against
all periodic physical tests. This explicitly retains the
circle condition rather than silently replacing it with a
free angular edge on the rectangular chart.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def CirclePeriodicGraph (h : ℝ→ℝ→ℝ) : Prop :=∀t φ,h t (φ+2*π)=h t φ

theorem circle_periodic_sum {h g : ℝ→ℝ→ℝ} (H : CirclePeriodicGraph h) (G : CirclePeriodicGraph g):
    CirclePeriodicGraph (sumPhysicalGraph h g) := by intro t φ;unfold sumPhysicalGraph;rw [H t φ,G t φ]

theorem circle_periodic_scale (c : ℝ) {h : ℝ→ℝ→ℝ} (H : CirclePeriodicGraph h):CirclePeriodicGraph (scalePhysicalGraph c h) := by
  intro t φ;unfold scalePhysicalGraph;rw [H t φ]

theorem infinite_closed_graph_circle_periodic (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ):CirclePeriodicGraph (infiniteClosedGraph n α j) := by
  intro t φ
  unfold infiniteClosedGraph infinitePhysicalGraph positiveInfiniteLeading
  apply tsum_congr
  intro i;unfold positiveFourierMode
  rw [show (n i:ℝ)*(φ+2*π)+α i=(n i:ℝ)*φ+α i+(n i:ℝ)*(2*π) by ring,cos_add_nat_mul_two_pi]

def periodicPhysicalGradient (h : {h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h ∧ CirclePeriodicGraph h}) :=diskEnergyVector h.2.1

def periodicPhysicalSubmodule {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀):Submodule ℝ DiskEnergyHilbert where
  carrier:=Set.range periodicPhysicalGradient
  zero_mem':=by
    refine ⟨⟨scalePhysicalGraph 0 h₀,physical_graph_scale 0 H,circle_periodic_scale 0 P⟩,?_⟩
    exact (disk_energy_vector_scale 0 H).trans (zero_smul ℝ _)
  add_mem':=by
    rintro _ _ ⟨h,rfl⟩ ⟨g,rfl⟩
    exact ⟨⟨sumPhysicalGraph h.1 g.1,physical_graph_add h.2.1 g.2.1,circle_periodic_sum h.2.2 g.2.2⟩,
      disk_energy_vector_add h.2.1 g.2.1⟩
  smul_mem':=by
    rintro c _ ⟨h,rfl⟩
    exact ⟨⟨scalePhysicalGraph c h.1,physical_graph_scale c h.2.1,circle_periodic_scale c h.2.2⟩,
      disk_energy_vector_scale c h.2.1⟩

def periodicPhysicalClosure {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀):Submodule ℝ DiskEnergyHilbert:=
  (periodicPhysicalSubmodule H P).topologicalClosure

instance periodic_physical_closure_complete {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀):
    CompleteSpace (periodicPhysicalClosure H P):=by unfold periodicPhysicalClosure;infer_instance

theorem periodic_gradient_closure_le {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀):
    periodicPhysicalClosure H P≤physicalGradientClosure := by
  apply Submodule.topologicalClosure_minimal
  · rintro v ⟨g,rfl⟩;exact disk_energy_vector_mem_closure g.2.1
  · unfold physicalGradientClosure;exact Submodule.isClosed_topologicalClosure _

theorem periodic_gradient_mem {h₀ g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    (G : PhysicalFiniteGraph g) (Q : CirclePeriodicGraph g):diskEnergyVector G∈periodicPhysicalClosure H P :=
  Submodule.le_topologicalClosure _ ⟨⟨g,G,Q⟩,rfl⟩

theorem periodic_closure_actual_approximants {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P):
    ∃g:ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g ∧ CirclePeriodicGraph g},
      Tendsto (fun n=>diskEnergyVector (g n).2.1) atTop (𝓝 u) := by
  change u∈closure (Set.range periodicPhysicalGradient) at U
  obtain ⟨v,V,L⟩:=mem_closure_iff_seq_limit.mp U
  choose g E using V
  exact ⟨g,L.congr fun n=>(E n).symm⟩

def periodicCubicWeakCorrection {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→Harmonic.fullQuad (measuredGraphR h) (measuredGraphA h) x≤B) : DiskEnergyHilbert:=
  (periodicPhysicalClosure H P).starProjection (cubicEnergySourceVector H B0 D)

theorem actual_periodic_infinite_cubic_weak_solution {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (D : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let H:=infinite_closed_graph_physical D.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:=infinitePhysicalEnergySup a b c M
    ∃u:DiskEnergyHilbert,u∈periodicPhysicalClosure H P ∧ ‖u‖^2/2≤B^2*graphQuadValue h ∧
      (∀g : ℝ→ℝ→ℝ,∀G : PhysicalFiniteGraph g,CirclePeriodicGraph g→inner ℝ u (diskEnergyVector G)=cubicGraphWeakWork h g) ∧
      ∃g:ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g ∧ CirclePeriodicGraph g},
        Tendsto (fun n=>diskEnergyVector (g n).2.1) atTop (𝓝 u) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  have H:=infinite_closed_graph_physical D.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg D.smooth.uniform.gap D.rim_positive D.middle D.axis_interior)
  let s:=cubicEnergySourceVector H B (fun x X=>actual_infinite_quad_uniform_bound D α X)
  let K:=periodicPhysicalClosure H P
  let u:=K.starProjection s
  have U:u∈K:=K.starProjection_apply_mem s
  have L:‖u‖≤‖s‖:=K.norm_starProjection_apply_le s
  have E:‖u‖^2≤‖s‖^2:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr L
  have A:=E.trans (cubic_source_vector_norm_bound H B (fun x X=>actual_infinite_quad_uniform_bound D α X))
  rw [disk_energy_norm_exact H] at A
  refine ⟨u,U,by linarith only [A],?_,periodic_closure_actual_approximants H P U⟩
  intro g G Q
  change inner ℝ (K.starProjection s) (diskEnergyVector G)=_
  rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr (periodic_gradient_mem H P G Q)]
  exact cubic_energy_source_pair_exact H G B (fun x X=>actual_infinite_quad_uniform_bound D α X)

#print axioms actual_periodic_infinite_cubic_weak_solution
end AdS4CFT3.DiskQES.Angular
