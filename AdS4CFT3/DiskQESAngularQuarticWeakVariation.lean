import AdS4CFT3.DiskQESAngularCubicWeakWork

/-!
# Actual quartic shape variation, integrated on the full disk

The quartic area coefficient is a genuine functional on
physical finite-energy graphs with bounded weighted
quadratic density. Its exact two-graph polynomial has
linear coefficient equal to the cubic geometric weak work.
This derives the cubic weak source from the actual full
mixed quartic shape entropy rather than postulating a
pointwise current or differentiating an uncontrolled
integral. The singular physical cutoff has already been
removed in the defining full-disk coefficient.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance quarticVariationFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def graphQD (h : ℝ→ℝ→ℝ) :=fullQuad (measuredGraphR h) (measuredGraphA h)
def graphCD (h g : ℝ→ℝ→ℝ) :=fullCross (measuredGraphR h) (measuredGraphA h) (measuredGraphR g) (measuredGraphA g)
def quarticMixedSecond (h g : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=x.1^2*((graphCD h g x)^2+2*graphQD h x*graphQD g x)/2
def quarticMixedThird (h g : ℝ→ℝ→ℝ) (x : ℝ×ℝ) :=x.1^2*graphCD h g x*graphQD g x

theorem physical_cross_density_bound {h g : ℝ→ℝ→ℝ} {B D : ℝ}
    (H : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD h x≤B)
    (G : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD g x≤D) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    |graphCD h g x|≤B+D := by
  have E:|graphCD h g x|≤1*graphQD h x+graphQD g x/1:=cross_density_weighted_young X (show (0:ℝ)<1 by norm_num) _ _ _ _
  simpa only [one_mul,div_one] using E.trans (by simpa only [one_mul,div_one] using add_le_add (H x X) (G x X))

theorem quartic_mixed_second_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B D : ℝ}
    (B0 : 0≤B) (D0 : 0≤D) (HB : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD h x≤B)
    (GD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD g x≤D):
    Integrable (quarticMixedSecond h g) diskMeasure := by
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  have Q:AEMeasurable (graphQD h) diskMeasure:=H.finiteQuad.aemeasurable
  have P:AEMeasurable (graphQD g) diskMeasure:=G.finiteQuad.aemeasurable
  have C:AEMeasurable (graphCD h g) diskMeasure:=I.aemeasurable
  have M:AEMeasurable (quarticMixedSecond h g) diskMeasure:=by unfold quarticMixedSecond;fun_prop
  apply (integrable_const (((B+D)^2+2*B*D)/2)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have Q0:0≤graphQD h x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have P0:0≤graphQD g x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have E:|graphCD h g x|≤B+D:=physical_cross_density_bound HB GD X
  have E2:(graphCD h g x)^2≤(B+D)^2:=by
    have L:|graphCD h g x|^2≤(B+D)^2:=(sq_le_sq₀ (abs_nonneg _) (add_nonneg B0 D0)).mpr E
    simpa only [sq_abs] using L
  have F:2*graphQD h x*graphQD g x≤2*B*D:=mul_le_mul (mul_le_mul_of_nonneg_left (HB x X) (by norm_num)) (GD x X) P0 (by positivity)
  have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  unfold quarticMixedSecond
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((mul_le_mul T (add_le_add E2 F) (by positivity) zero_le_one).trans_eq (one_mul _)) (by norm_num)

theorem quartic_mixed_third_integrable {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B D : ℝ}
    (B0 : 0≤B) (D0 : 0≤D) (HB : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD h x≤B)
    (GD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD g x≤D):
    Integrable (quarticMixedThird h g) diskMeasure := by
  have I:=full_cross_integrable H.measuredR H.measuredA G.measuredR G.measuredA H.finiteQuad G.finiteQuad
  have P:AEMeasurable (graphQD g) diskMeasure:=G.finiteQuad.aemeasurable
  have C:AEMeasurable (graphCD h g) diskMeasure:=I.aemeasurable
  have M:AEMeasurable (quarticMixedThird h g) diskMeasure:=by unfold quarticMixedThird;fun_prop
  apply (integrable_const ((B+D)*D)).mono' M.aestronglyMeasurable
  filter_upwards [ae_actual_depth] with x X
  have P0:0≤graphQD g x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
  have E:=physical_cross_density_bound HB GD X
  have T:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
  unfold quarticMixedThird
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs (graphCD h g x),Real.norm_of_nonneg P0]
  exact mul_le_mul ((mul_le_mul T E (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (GD x X) P0 (add_nonneg B0 D0)

theorem actual_quartic_graph_polynomial_ae {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) (eps : ℝ):
    (fun x=>fullQuartic (measuredGraphR (sumPhysicalGraph h (scalePhysicalGraph eps g)))
      (measuredGraphA (sumPhysicalGraph h (scalePhysicalGraph eps g))) x)=ᵐ[diskMeasure]
      (fun x=>fullQuartic (measuredGraphR h) (measuredGraphA h) x+eps*cubicGraphWeakDensity h g x+
        eps^2*quarticMixedSecond h g x+eps^3*quarticMixedThird h g x+
        eps^4*fullQuartic (measuredGraphR g) (measuredGraphA g) x) := by
  filter_upwards [ae_actual_depth] with x X
  unfold fullQuartic cubicGraphWeakDensity quarticMixedSecond quarticMixedThird graphQD graphCD fullCross fullQuad measuredGraphR measuredGraphA
  rw [graph_radial_add H.jets (graph_jets_scale eps G.jets) X x.2,graph_angular_add H.jets (graph_jets_scale eps G.jets) X x.2,
    graph_radial_scale eps G.jets X x.2,graph_angular_scale eps G.jets X x.2]
  simp only [actual_quad_quartic_relation X]
  unfold quadratic crossDensity;ring

theorem actual_quartic_graph_polynomial {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B D : ℝ}
    (B0 : 0≤B) (D0 : 0≤D) (HB : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD h x≤B)
    (GD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD g x≤D) (eps : ℝ):
    graphQuarticValue (sumPhysicalGraph h (scalePhysicalGraph eps g))=graphQuarticValue h+eps*cubicGraphWeakWork h g+
      eps^2*(∫x,quarticMixedSecond h g x ∂diskMeasure)+eps^3*(∫x,quarticMixedThird h g x ∂diskMeasure)+eps^4*graphQuarticValue g := by
  have I:=bounded_physical_quad_quartic_integrable H B0 HB
  have J:=cubic_weak_work_integrable H G B0 HB
  have K:=quartic_mixed_second_integrable H G B0 D0 HB GD
  have L:=quartic_mixed_third_integrable H G B0 D0 HB GD
  have M:=bounded_physical_quad_quartic_integrable G D0 GD
  let P:=fullQuartic (measuredGraphR h) (measuredGraphA h)
  let Q:=fullQuartic (measuredGraphR g) (measuredGraphA g)
  have I1:Integrable (fun x=>P x+eps*cubicGraphWeakDensity h g x) diskMeasure:=I.add (J.const_mul eps)
  have I2:Integrable (fun x=>P x+eps*cubicGraphWeakDensity h g x+eps^2*quarticMixedSecond h g x) diskMeasure:=I1.add (K.const_mul (eps^2))
  have I3:Integrable (fun x=>P x+eps*cubicGraphWeakDensity h g x+eps^2*quarticMixedSecond h g x+
      eps^3*quarticMixedThird h g x) diskMeasure:=I2.add (L.const_mul (eps^3))
  unfold graphQuarticValue cubicGraphWeakWork
  rw [integral_congr_ae (actual_quartic_graph_polynomial_ae H G eps)]
  change (∫x,P x+eps*cubicGraphWeakDensity h g x+eps^2*quarticMixedSecond h g x+eps^3*quarticMixedThird h g x+eps^4*Q x ∂diskMeasure)=_
  rw [integral_add I3 (M.const_mul (eps^4)),integral_add I2 (L.const_mul (eps^3)),
    integral_add I1 (K.const_mul (eps^2)),integral_add I (J.const_mul eps)]
  simp_rw [integral_const_mul]

theorem actual_integrated_quartic_first_variation {h g : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (G : PhysicalFiniteGraph g) {B D : ℝ}
    (B0 : 0≤B) (D0 : 0≤D) (HB : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD h x≤B)
    (GD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→graphQD g x≤D):
    HasDerivAt (fun eps=>graphQuarticValue (sumPhysicalGraph h (scalePhysicalGraph eps g))) (cubicGraphWeakWork h g) 0 := by
  let F:=fun eps:ℝ=>graphQuarticValue h+eps*cubicGraphWeakWork h g+
      eps^2*(∫x,quarticMixedSecond h g x ∂diskMeasure)+eps^3*(∫x,quarticMixedThird h g x ∂diskMeasure)+eps^4*graphQuarticValue g
  have E:(fun eps=>graphQuarticValue (sumPhysicalGraph h (scalePhysicalGraph eps g)))=F:=
    funext (actual_quartic_graph_polynomial H G B0 D0 HB GD)
  rw [E]
  have A:=(((((hasDerivAt_id' (0:ℝ)).mul_const (cubicGraphWeakWork h g)).const_add (graphQuarticValue h)).fun_add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (∫x,quarticMixedSecond h g x ∂diskMeasure))).fun_add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 3).mul_const (∫x,quarticMixedThird h g x ∂diskMeasure))).fun_add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 4).mul_const (graphQuarticValue g))
  simpa [F] using A

#print axioms actual_integrated_quartic_first_variation
end AdS4CFT3.DiskQES.Angular
