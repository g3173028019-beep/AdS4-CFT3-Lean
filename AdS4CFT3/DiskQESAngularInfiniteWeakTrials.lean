import AdS4CFT3.DiskQESAngularInfiniteLeadingEntropy

/-!
# Full infinite weak stationarity against infinite physical trials

The previous finite-phase test identity extends to the
complete class of independently summable real Fourier
physical Green trials, also allowing distinct mode families
and phases. The measured mixed cross term converges in the
true weighted energy, while fixed infinite source work is
controlled by dominated height convergence. The resulting
quadratic shape functional is minimized exactly against
these actual finite-energy physical perturbations.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance infiniteTrialFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem fixed_infinite_force_trial_height_limit {n q : ℕ→ℕ} {j f : ℕ→ℝ→ℝ} {a C b D : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α β : ℕ→ℝ)
    (G : UniformInteriorFourierData q f b D):
    Tendsto (fun N=>affineSourceValue (infiniteClosedForce n α j) (physicalFourierPartial q β f N)) atTop
      (𝓝 (affineSourceValue (infiniteClosedForce n α j) (infiniteClosedGraph q β f))) := by
  unfold affineSourceValue
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>(∑'i,M i)*(∑'i,infiniteFourierEnvelope q b D i))
  · exact Eventually.of_forall fun N=>((infinite_closed_force_continuous H α).measurable.mul
      (physical_fourier_partial_contract G β N).measuredHeight).aestronglyMeasurable
  · exact Eventually.of_forall fun N=>by
      filter_upwards [ae_actual_depth] with x X
      rw [norm_mul]
      exact mul_le_mul (infinite_closed_force_bound H α x) (partial_height_uniform_bound G β N (Ioo_subset_Icc_self X))
        (norm_nonneg _) (tsum_nonneg H.amplitude_nonneg)
  · exact integrable_const _
  · filter_upwards [ae_actual_depth] with x X
    exact (infinite_height_pointwise_limit G β (Ioo_subset_Icc_self X)).const_mul _

theorem infinite_actual_infinite_test_weak {n q : ℕ→ℕ} {j f : ℕ→ℝ→ℝ} {a C b D : ℝ} {M N : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (G : SummableInteriorFourierData q f b D N) (β : ℕ→ℝ) (P : OrthogonalPhaseFamily q β):
    graphCrossValue (infiniteClosedGraph n α j) (infiniteClosedGraph q β f)+
      affineSourceValue (infiniteClosedForce n α j) (infiniteClosedGraph q β f)=0 := by
  let h:=infiniteClosedGraph n α j
  have X:=infinite_cross_with_fixed_graph_limit G β P (infinite_closed_graph_physical H α O)
  have Y:Tendsto (fun k=>graphCrossValue h (physicalFourierPartial q β f k)) atTop
      (𝓝 (graphCrossValue h (infiniteClosedGraph q β f))):=by
    rw [graph_cross_symmetric h (infiniteClosedGraph q β f)]
    apply X.congr;intro k;exact graph_cross_symmetric _ _
  have E:=Y.add (fixed_infinite_force_trial_height_limit H α β G.uniform)
  have Z:Tendsto (fun k=>graphCrossValue h (physicalFourierPartial q β f k)+
      affineSourceValue (infiniteClosedForce n α j) (physicalFourierPartial q β f k)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr
    intro k
    exact (infinite_actual_finite_test_weak H α O (Finset.range k) q β f
      (fun i=>positiveLeadingResponse (q i) (f i)) (fun i _=>(actual_positive_leading_mode (G.uniform.positive i) (G.uniform.source i)).physical)).symm
  exact tendsto_nhds_unique E Z

def affineJacobiShapeFunctional (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) := graphQuadValue h+affineSourceValue F h

theorem actual_infinite_trial_functional_gap {n q : ℕ→ℕ} {j f : ℕ→ℝ→ℝ} {a C b D : ℝ} {M N : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (G : SummableInteriorFourierData q f b D N) (β : ℕ→ℝ) (P : OrthogonalPhaseFamily q β):
    let h:=infiniteClosedGraph n α j
    let g:=infiniteClosedGraph q β f
    let F:=infiniteClosedForce n α j
    affineJacobiShapeFunctional F (sumPhysicalGraph h g)=affineJacobiShapeFunctional F h+graphQuadValue g := by
  dsimp only
  have H0:=infinite_closed_graph_physical H α O
  have G0:=infinite_closed_graph_physical G β P
  unfold affineJacobiShapeFunctional
  rw [graph_quad_add_exact H0 G0,affine_source_add_graph (infinite_affine_source_integrable H α H0)
    (infinite_affine_source_integrable H α G0)]
  linarith only [infinite_actual_infinite_test_weak H α O G β P]

theorem actual_infinite_physical_trial_minimum {n q : ℕ→ℕ} {j f : ℕ→ℝ→ℝ} {a C b D : ℝ} {M N : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (G : SummableInteriorFourierData q f b D N) (β : ℕ→ℝ) (P : OrthogonalPhaseFamily q β):
    affineJacobiShapeFunctional (infiniteClosedForce n α j) (infiniteClosedGraph n α j)≤
      affineJacobiShapeFunctional (infiniteClosedForce n α j)
        (sumPhysicalGraph (infiniteClosedGraph n α j) (infiniteClosedGraph q β f)) := by
  rw [actual_infinite_trial_functional_gap H α O G β P]
  exact le_add_of_nonneg_right graph_value_nonneg

#print axioms infinite_actual_infinite_test_weak
#print axioms actual_infinite_physical_trial_minimum
end AdS4CFT3.DiskQES.Angular
