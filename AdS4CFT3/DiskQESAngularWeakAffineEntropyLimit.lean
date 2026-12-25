import AdS4CFT3.DiskQESAngularWeakEnergyAreaContinuity

/-!
# Physical affine generalized entropy on the complete weak height space

The supplied smooth infinite matter force is a true L²
class, and its measured affine work is the L² pairing with
the canonically reconstructed height. The exact geometric
area defect is continuous in the actual weighted-gradient
norm. Thus along genuine physical graph approximants the
already renormalized physical-z generalized entropy finite
parts converge to a unique weak energy/height entropy.
The order of limits is explicit: physical cutoff is removed
for each physical graph before the graph limit. We do not
assert that the unregularized pointwise weak height has a
classical physical cutoff chart or that the two limits
commute without a further trace estimate.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff
local instance weakAffineEntropyFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem infinite_force_memLp {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ):MemLp (infiniteClosedForce n α j) 2 diskMeasure := by
  have F:Measurable (infiniteClosedForce n α j):=(infinite_closed_force_continuous H α).measurable
  rw [memLp_two_iff_integrable_sq F.aestronglyMeasurable]
  apply (integrable_const ((∑'i,M i)^2)).mono' ((F.pow_const (2:ℕ)).aestronglyMeasurable)
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (tsum_nonneg H.amplitude_nonneg)).mpr (by simpa only [Real.norm_eq_abs] using infinite_closed_force_bound H α x)

def infiniteForceL2 {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) : DiskGradientL2:=
  (infinite_force_memLp H α).toLp (infiniteClosedForce n α j)

theorem infinite_actual_affine_L2_pair {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (D : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h):
    inner ℝ (infiniteForceL2 D α) (diskPhysicalHeightL2 H)=affineSourceValue (infiniteClosedForce n α j) h :=
  actual_L2_inner_real (infinite_force_memLp D α) (physical_graph_height_memLp H)

def weakAffineShapeEntropy (F w : DiskGradientL2) (u : DiskEnergyHilbert) (eps : ℝ) :=
  weakPhysicalAreaDefect u/eps+inner ℝ F w

def actualAffineShapeEntropy (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (measuredGraphR h) (measuredGraphA h) 1/eps+affineSourceValue F h

def actualAffinePhysicalEntropy (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-2*π/(p*eps)+affineSourceValue F h

theorem actual_affine_general_graph_cutoff (F : ℝ×ℝ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {eps : ℝ}
    (P : 0<eps):Tendsto (actualAffinePhysicalEntropy F h eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualAffineShapeEntropy F h eps)) := by
  obtain ⟨C,C0,B⟩:=H.uvCubic
  have T:=uniform_log_radius_trace (h:=measuredGraphHeight h) C0 B
  have D:=actual_nonradial_physical_finite_part H.measuredHeight T H.finiteQuad
  have A:=(D.div_const eps).add_const (affineSourceValue F h)
  rw [show (-2*π+fullAreaDefect (measuredGraphR h) (measuredGraphA h) 1)/eps+affineSourceValue F h=
      -2*π/eps+actualAffineShapeEntropy F h eps by unfold actualAffineShapeEntropy;ring] at A
  apply A.congr;intro p;unfold actualAffinePhysicalEntropy;ring

theorem weak_affine_entropy_physical_graph_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (D : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) (g : ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g})
    (L : Tendsto (fun k=>diskEnergyVector (g k).2) atTop (𝓝 u)) (eps : ℝ):
    Tendsto (fun k=>actualAffineShapeEntropy (infiniteClosedForce n α j) (g k).1 eps) atTop
      (𝓝 (weakAffineShapeEntropy (infiniteForceL2 D α) (physicalClosureHeight H U) u eps)) := by
  have A:=physical_closure_height_actual_limit H U g L
  have B:Tendsto (fun _ : ℕ=>infiniteForceL2 D α) atTop (𝓝 (infiniteForceL2 D α)):=tendsto_const_nhds
  have E:=(weak_physical_area_actual_approximation g L).div_const eps
  have C:=E.add (B.inner (𝕜:=ℝ) A)
  apply C.congr
  intro k
  unfold actualAffineShapeEntropy
  rw [infinite_actual_affine_L2_pair D α (g k).2]

theorem weak_affine_entropy_ordered_physical_cutoff {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (D : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {h₀ : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h₀)
    {u : DiskEnergyHilbert} (U : u∈physicalGradientClosure) {eps : ℝ} (P : 0<eps):
    ∃g : ℕ→{g : ℝ→ℝ→ℝ // PhysicalFiniteGraph g},
      Tendsto (fun k=>diskEnergyVector (g k).2) atTop (𝓝 u) ∧
      (∀k,Tendsto (actualAffinePhysicalEntropy (infiniteClosedForce n α j) (g k).1 eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualAffineShapeEntropy (infiniteClosedForce n α j) (g k).1 eps))) ∧
      Tendsto (fun k=>(-2*π/eps+actualAffineShapeEntropy (infiniteClosedForce n α j) (g k).1 eps)) atTop
        (𝓝 (-2*π/eps+weakAffineShapeEntropy (infiniteForceL2 D α) (physicalClosureHeight H U) u eps)) := by
  obtain ⟨g,L⟩:=physical_gradient_closure_has_actual_approximants H U
  exact ⟨g,L,fun k=>actual_affine_general_graph_cutoff _ (g k).2 P,
    (weak_affine_entropy_physical_graph_limit D α H U g L eps).const_add _⟩

#print axioms weak_affine_entropy_physical_graph_limit
#print axioms weak_affine_entropy_ordered_physical_cutoff
end AdS4CFT3.DiskQES.Angular
