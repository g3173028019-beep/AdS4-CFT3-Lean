import AdS4CFT3.DiskQESAngularPeriodicWeakHeightCorrection
import AdS4CFT3.DiskQESAngularWeakCubicCorrectedEntropy

/-!
# True periodic physical corrected graph sequence and its ordered-cutoff entropy

The canonical weak circle correction can be approximated by
actual 2π-periodic physical graphs. Adding the actual
periodic leading graph with the correct powers ε and ε³
preserves periodicity at every approximant. These periodic
corrected graphs have genuine true physical-z renormalized
finite entropy. Their energy and height limits yield the
canonical weak entropy, with the cutoff removed before the
strong graph approximation limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular

theorem periodic_weak_corrected_entropy_limit {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (D : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (P : CirclePeriodicGraph h) {u : DiskEnergyHilbert} (U : u∈periodicPhysicalClosure H P) {eps : ℝ} (E : 0<eps):
    let v:=weakCubicCorrectedVector H u eps
    let V:=weak_cubic_corrected_vector_mem H (periodic_gradient_closure_le H P U) eps
    ∃g:ℕ→{h : ℝ→ℝ→ℝ // PhysicalFiniteGraph h ∧ CirclePeriodicGraph h},
      Tendsto (fun k=>diskEnergyVector (g k).2.1) atTop (𝓝 u) ∧
      (let hε:=fun k=>actualCorrectedPhysicalApproximation H (g k).2.1 eps
       (∀k,CirclePeriodicGraph (hε k).1) ∧
       Tendsto (fun k=>diskPhysicalHeightL2 (hε k).2) atTop (𝓝 (physicalClosureHeight H V)) ∧
       Tendsto (fun k=>diskEnergyVector (hε k).2) atTop (𝓝 v) ∧
       (∀k,Tendsto (actualAffinePhysicalEntropy (infiniteClosedForce n α j) (hε k).1 eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+actualAffineShapeEntropy (infiniteClosedForce n α j) (hε k).1 eps))) ∧
       Tendsto (fun k=>actualAffineShapeEntropy (infiniteClosedForce n α j) (hε k).1 eps) atTop
        (𝓝 (weakAffineShapeEntropy (infiniteForceL2 D α) (physicalClosureHeight H V) v eps))) := by
  dsimp only
  obtain ⟨g,L⟩:=periodic_closure_actual_approximants H P U
  let hε:=fun k=>actualCorrectedPhysicalApproximation H (g k).2.1 eps
  have A:Tendsto (fun k=>diskEnergyVector (hε k).2) atTop (𝓝 (weakCubicCorrectedVector H u eps)):=by
    have B:Tendsto (fun _ : ℕ=>eps • diskEnergyVector H) atTop (𝓝 (eps • diskEnergyVector H)):=tendsto_const_nhds
    apply (B.add (L.const_smul (eps^3))).congr
    intro k;exact (actual_corrected_physical_approximation_vector H (g k).2.1 eps).symm
  have V:=weak_cubic_corrected_vector_mem H (periodic_gradient_closure_le H P U) eps
  refine ⟨g,L,?_,physical_closure_height_actual_limit H V hε A,A,
    fun k=>actual_affine_general_graph_cutoff _ (hε k).2 E,
    weak_affine_entropy_physical_graph_limit D α H V hε A eps⟩
  intro k
  exact circle_periodic_sum (circle_periodic_scale eps P) (circle_periodic_scale (eps^3) (g k).2.2)

#print axioms periodic_weak_corrected_entropy_limit
end AdS4CFT3.DiskQES.Angular
