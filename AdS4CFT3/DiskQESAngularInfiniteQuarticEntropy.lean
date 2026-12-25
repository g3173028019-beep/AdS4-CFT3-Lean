import AdS4CFT3.DiskQESAngularInfiniteWeightedGradient

/-!
# Exact physical quartic area and entropy on a genuine infinite response

The full, physically weighted gradient of the summed graph
has a common bound under the proved shared support-gap
conditions. Its true mixed quartic density is integrable
and is the limit of the actual partial quartic densities.
The exact nonlinear area expansion can therefore be used
through order ε³ of the affine generalized entropy. The
quartic is computed on the full summed graph, before angular
integration; no decomposition into isolated harmonics is
made. This is a fixed-leading-shape cubic coefficient, not
a claim that the nonlinear third-order correcting graph has
already been constructed for the infinite source.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance infiniteQuarticFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

theorem bounded_physical_quad_quartic_integrable {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {B : ℝ} (B0 : 0≤B)
    (D : ∀x : ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad (measuredGraphR h) (measuredGraphA h) x≤B):
    Integrable (fullQuartic (measuredGraphR h) (measuredGraphA h)) diskMeasure := by
  let Q:=fullQuad (measuredGraphR h) (measuredGraphA h)
  let P:=fullQuartic (measuredGraphR h) (measuredGraphA h)
  have M: AEMeasurable (fun x:ℝ×ℝ=>x.1^2*(Q x)^2/2) diskMeasure:=
    ((measurable_fst.aemeasurable.pow_const 2).mul (H.finiteQuad.aemeasurable.pow_const 2)).div_const 2
  have M1:AEMeasurable P diskMeasure:=by
    apply M.congr
    filter_upwards [ae_actual_depth] with x X
    exact (actual_quad_quartic_relation X _ _).symm
  apply (integrable_const (B^2/2)).mono' M1.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have Q0:0≤Q x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have Q1:(Q x)^2≤B^2:=(sq_le_sq₀ Q0 B0).mpr (D x X)
  have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  have E:P x=x.1^2*(Q x)^2/2:=actual_quad_quartic_relation X _ _
  rw [Real.norm_eq_abs,E,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_mul T Q1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (by norm_num)

theorem actual_infinite_quartic_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    Integrable (fullQuartic (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j))) diskMeasure := by
  have E:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _) E
  exact bounded_physical_quad_quartic_integrable (infinite_closed_graph_physical H.smooth α O) B
    (fun x X=>actual_infinite_quad_uniform_bound H α X)

theorem actual_infinite_partial_quartic_integrable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (N : ℕ):
    Integrable (fullQuartic (measuredGraphR (physicalFourierPartial n α j N)) (measuredGraphA (physicalFourierPartial n α j N))) diskMeasure := by
  have E:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _) E
  exact bounded_physical_quad_quartic_integrable (physical_fourier_partial_contract H.smooth.uniform α N) B
    (fun x X=>actual_infinite_partial_quad_uniform_bound H α N X)

theorem actual_infinite_quartic_convergence {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ):
    Tendsto (fun N=>graphQuarticValue (physicalFourierPartial n α j N)) atTop
      (𝓝 (graphQuarticValue (infiniteClosedGraph n α j))) := by
  let B:=infinitePhysicalEnergySup a b c M
  have E:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have B0:0≤B:=mul_nonneg (sq_nonneg _) E
  unfold graphQuarticValue
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>B^2/2)
  · exact Eventually.of_forall fun N=>(actual_infinite_partial_quartic_integrable H α N).aestronglyMeasurable
  · exact Eventually.of_forall fun N=>by
      filter_upwards [ae_actual_depth] with x X
      let h:=physicalFourierPartial n α j N
      let Q:=fullQuad (measuredGraphR h) (measuredGraphA h) x
      have Q0:0≤Q:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      have Q1:Q^2≤B^2:=(sq_le_sq₀ Q0 B0).mpr (actual_infinite_partial_quad_uniform_bound H α N X)
      have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
      have D:fullQuartic (measuredGraphR h) (measuredGraphA h) x=x.1^2*Q^2/2:=actual_quad_quartic_relation X _ _
      change ‖fullQuartic (measuredGraphR h) (measuredGraphA h) x‖≤_
      rw [Real.norm_eq_abs,D,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right ((mul_le_mul T Q1 (sq_nonneg _) zero_le_one).trans_eq (one_mul _)) (by norm_num)
  · exact integrable_const _
  · filter_upwards [ae_actual_depth,infinite_closed_graph_quad_limit_ae H.smooth α] with x X Q
    have E1 (N:ℕ):fullQuartic (measuredGraphR (physicalFourierPartial n α j N)) (measuredGraphA (physicalFourierPartial n α j N)) x=
        x.1^2*(fullQuad (measuredGraphR (physicalFourierPartial n α j N)) (measuredGraphA (physicalFourierPartial n α j N)) x)^2/2:=
      actual_quad_quartic_relation X _ _
    have E2:fullQuartic (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) x=
        x.1^2*(fullQuad (measuredGraphR (infiniteClosedGraph n α j)) (measuredGraphA (infiniteClosedGraph n α j)) x)^2/2:=
      actual_quad_quartic_relation X _ _
    rw [E2]
    exact (((Q.pow 2).const_mul (x.1^2)).div_const 2).congr (fun N=>(E1 N).symm)

theorem actual_infinite_affine_cubic_coefficient {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let F:=infiniteClosedForce n α j
    Tendsto (fun eps:ℝ=>(affineLeadingShapeEntropy F h eps+eps*graphQuadValue h)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-graphQuarticValue h)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  let F:=infiniteClosedForce n α j
  have G:=infinite_closed_graph_physical H.smooth α O
  have Q:=actual_infinite_quartic_integrable H α O
  have W:=infinite_actual_self_work H.smooth α O
  have W0:affineSourceValue F h= -2*graphQuadValue h:=by change 2*graphQuadValue h+affineSourceValue F h=0 at W;linarith only [W]
  have E:=full_area_quartic_limit G.finiteQuad Q
  change Tendsto (fun eps:ℝ=>(fullAreaDefect (measuredGraphR h) (measuredGraphA h) eps-eps^2*graphQuadValue h)/eps^4)
    (𝓝[≠] (0:ℝ)) (𝓝 (-graphQuarticValue h)) at E
  apply (E.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have N0:eps≠0:=(show 0<eps from Z).ne'
  change _=(affineLeadingShapeEntropy F h eps+eps*graphQuadValue h)/eps^3
  unfold affineLeadingShapeEntropy
  rw [W0];field_simp [N0] <;>ring

#print axioms actual_infinite_quartic_integrable
#print axioms actual_infinite_quartic_convergence
#print axioms actual_infinite_affine_cubic_coefficient
end AdS4CFT3.DiskQES.Angular
