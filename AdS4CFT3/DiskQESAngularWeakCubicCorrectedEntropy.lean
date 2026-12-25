import AdS4CFT3.DiskQESAngularWeakAffineEntropyLimit

/-!
# The physical approximating entropy of the actual weak cubic QES graph

The complete cubic energy-space correction is added to the
actual leading physical graph with its correct ε³ scaling.
There is a sequence of genuinely physical corrected graphs
with exactly that order of perturbation whose weighted
energy and height limits are the canonical weak corrected
shape. At fixed positive coupling their true physical-z
renormalized finite entropies converge to the weak affine
shape entropy. The cutoff and approximation orders are
explicit; no pointwise weak-height cutoff interchange is
asserted.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def weakCubicCorrectedVector {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (u : DiskEnergyHilbert) (eps : ℝ) :=
  eps • diskEnergyVector H+eps^3 • u

theorem weak_cubic_corrected_vector_mem {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (eps : ℝ):
    weakCubicCorrectedVector H u eps∈physicalGradientClosure :=
  physicalGradientClosure.add_mem (physicalGradientClosure.smul_mem eps (disk_energy_vector_mem_closure H))
    (physicalGradientClosure.smul_mem (eps^3) U)

def actualCorrectedPhysicalApproximation {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (eps : ℝ) :
    {h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h} :=
  ⟨sumPhysicalGraph (scalePhysicalGraph eps h) (scalePhysicalGraph (eps^3) g),
    physical_graph_add (physical_graph_scale eps H) (physical_graph_scale (eps^3) G)⟩

theorem actual_corrected_physical_approximation_vector {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (eps : ℝ):
    diskEnergyVector (actualCorrectedPhysicalApproximation H G eps).2=weakCubicCorrectedVector H (diskEnergyVector G) eps := by
  unfold actualCorrectedPhysicalApproximation weakCubicCorrectedVector
  exact (disk_energy_vector_add (physical_graph_scale eps H) (physical_graph_scale (eps^3) G)).trans
    (congrArg₂ (·+·) (disk_energy_vector_scale eps H) (disk_energy_vector_scale (eps^3) G))

theorem actual_weak_cubic_corrected_entropy_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (D : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {eps : ℝ} (P : 0<eps):
    let v:=weakCubicCorrectedVector H u eps
    let V:=weak_cubic_corrected_vector_mem H U eps
    ∃g:ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h},
      Tendsto (fun k=>diskEnergyVector (g k).2) atTop (𝓝 u) ∧
      (let hε:=fun k=>actualCorrectedPhysicalApproximation H (g k).2 eps
       Tendsto (fun k=>diskPhysicalHeightL2 (hε k).2) atTop (𝓝 (physicalClosureHeight H V)) ∧
       Tendsto (fun k=>diskEnergyVector (hε k).2) atTop (𝓝 v) ∧
       (∀k,Tendsto (actualAffinePhysicalEntropy (infiniteClosedForce n α j) (hε k).1 eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualAffineShapeEntropy (infiniteClosedForce n α j) (hε k).1 eps))) ∧
       Tendsto (fun k=>actualAffineShapeEntropy (infiniteClosedForce n α j) (hε k).1 eps) atTop
        (𝓝 (weakAffineShapeEntropy (infiniteForceL2 D α) (physicalClosureHeight H V) v eps))) := by
  dsimp only
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  let hε:=fun k=>actualCorrectedPhysicalApproximation H (g k).2 eps
  have E:Tendsto (fun k=>diskEnergyVector (hε k).2) atTop (𝓝 (weakCubicCorrectedVector H u eps)):=by
    have A: Tendsto (fun _ : ℕ=>eps • diskEnergyVector H) atTop (𝓝 (eps • diskEnergyVector H)):=tendsto_const_nhds
    have B:=A.add (L.const_smul (eps^3))
    apply B.congr;intro k;exact (actual_corrected_physical_approximation_vector H (g k).2 eps).symm
  have V:=weak_cubic_corrected_vector_mem H U eps
  exact ⟨g,L,physical_closure_height_actual_limit H V hε E,E,
    fun k=>actual_affine_general_graph_cutoff _ (hε k).2 P,
    weak_affine_entropy_physical_graph_limit D α H V hε E eps⟩

#print axioms actual_weak_cubic_corrected_entropy_limit
end AdS4CFT3.DiskQES.Angular
