import AdS4CFT3.DiskQESAngularInfiniteWeakStationarity

/-!
# Actual physical-z leading generalized entropy of the infinite response

Finite true quadratic energy suffices for the leading
semiclassical area coefficient; unlike a quartic expansion,
no assumption of globally bounded gradient is required.
The true nonlinear area is dominated by the Jacobi energy,
its scaled density tends to the exact quadratic density,
and the genuine physical-z UV subtraction is valid at
fixed positive coupling. For the actual infinite linear
response the source work equals minus twice its energy,
so the leading on-shell affine shape entropy is −ε Q(h).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic RoughCutoff

theorem full_area_integrated_quadratic_limit {p q : ℝ×ℝ→ℝ}
    (I : Integrable (fullQuad p q) diskMeasure):
    Tendsto (fun eps:ℝ=>fullAreaDefect p q eps/eps^2) (𝓝[≠] (0:ℝ))
      (𝓝 (∫x,fullQuad p q x ∂diskMeasure)) := by
  let Q:=fullQuad p q
  let F:=fun eps (x:ℝ×ℝ)=>damped eps x.1 (Q x)
  have H:Tendsto (fun eps:ℝ=>∫x,F eps x ∂diskMeasure) (𝓝 (0:ℝ)) (𝓝 (∫x,Q x ∂diskMeasure)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) Q
    · exact Eventually.of_forall fun eps=>((damped_cont eps).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk I.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    · exact Eventually.of_forall fun eps=>by
        filter_upwards [ae_actual_depth] with x X
        obtain ⟨A,B⟩:=damping_bounds (quadratic_nonneg (Ioo_subset_Icc_self X) (p x) (q x)) eps x.1
        change ‖damped eps x.1 (quadratic x.1 (p x) (q x))‖≤quadratic x.1 (p x) (q x)
        rw [Real.norm_eq_abs,abs_of_nonneg A];exact B
    · exact I
    · exact ae_of_all _ fun x=>by
        have C:Continuous (fun eps:ℝ=>F eps x):=by unfold F damped;fun_prop (disch:=first | positivity | intro x;positivity)
        have L:=C.continuousAt.tendsto (x:=(0:ℝ))
        rw [show F 0 x=Q x by unfold F damped;norm_num <;> ring] at L;exact L
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have Z:eps≠0:=by simpa using E
  have D:fullAreaDefect p q eps=eps^2*(∫x,F eps x ∂diskMeasure):=by
    unfold fullAreaDefect;rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    exact area_damped X eps (p x) (q x)
  rw [D];field_simp [Z]

def affineLeadingShapeEntropy (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (measuredGraphR h) (measuredGraphA h) eps/eps+eps*affineSourceValue F h

def affineLeadingPhysicalEntropy (F : ℝ×ℝ→ℝ) (h : ℝ→ℝ→ℝ) (eps p : ℝ) :=
  fullPhysicalArea p (measuredGraphHeight (scalePhysicalGraph eps h)) (measuredGraphR (scalePhysicalGraph eps h))
    (measuredGraphA (scalePhysicalGraph eps h))/eps-2*π/(p*eps)+eps*affineSourceValue F h

theorem scaled_graph_area_defect {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) (eps : ℝ):
    fullAreaDefect (measuredGraphR (scalePhysicalGraph eps h)) (measuredGraphA (scalePhysicalGraph eps h)) 1=
      fullAreaDefect (measuredGraphR h) (measuredGraphA h) eps := by
  unfold fullAreaDefect
  apply integral_congr_ae
  filter_upwards [ae_actual_depth] with x X
  unfold measuredGraphR measuredGraphA
  rw [graph_radial_scale eps H.jets X x.2,graph_angular_scale eps H.jets X x.2,one_mul,one_mul]

theorem actual_affine_leading_cutoff (F : ℝ×ℝ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h) {eps : ℝ}
    (P : 0<eps):Tendsto (affineLeadingPhysicalEntropy F h eps) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+affineLeadingShapeEntropy F h eps)) := by
  have G:=physical_graph_scale eps H
  obtain ⟨C,C0,B⟩:=G.uvCubic
  have T:=uniform_log_radius_trace (h:=measuredGraphHeight (scalePhysicalGraph eps h)) C0 B
  have D:=actual_nonradial_physical_finite_part G.measuredHeight T G.finiteQuad
  rw [scaled_graph_area_defect H eps] at D
  have A:=(D.div_const eps).add_const (eps*affineSourceValue F h)
  rw [show (-2*π+fullAreaDefect (measuredGraphR h) (measuredGraphA h) eps)/eps+eps*affineSourceValue F h=
    -2*π/eps+affineLeadingShapeEntropy F h eps by unfold affineLeadingShapeEntropy;ring] at A
  apply A.congr;intro p;unfold affineLeadingPhysicalEntropy;ring

theorem affine_leading_entropy_coefficient (F : ℝ×ℝ→ℝ) {h : ℝ→ℝ→ℝ} (H : PhysicalFiniteGraph h)
    (W : 2*graphQuadValue h+affineSourceValue F h=0):
    Tendsto (fun eps:ℝ=>affineLeadingShapeEntropy F h eps/eps) (𝓝[>] (0:ℝ)) (𝓝 (-graphQuadValue h)) := by
  have A:=(full_area_integrated_quadratic_limit H.finiteQuad).add_const (affineSourceValue F h)
  change Tendsto _ _ (𝓝 (graphQuadValue h+affineSourceValue F h)) at A
  rw [show graphQuadValue h+affineSourceValue F h= -graphQuadValue h by linarith only [W]] at A
  apply (A.mono_left (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have Z:eps≠0:=(show 0<eps from E).ne'
  unfold affineLeadingShapeEntropy;field_simp [Z] <;> ring

theorem actual_infinite_leading_physical_entropy {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α):
    let h:=infiniteClosedGraph n α j
    let F:=infiniteClosedForce n α j
    PhysicalFiniteGraph h ∧
      (∀eps:ℝ,PhysicalFiniteGraph (scalePhysicalGraph eps h)) ∧
      (∀t∈Ioo (0:ℝ) 1,∀φ,jacobiPDE h t φ=F (t,φ)) ∧
      Integrable (fun x=>F x*measuredGraphHeight h x) diskMeasure ∧
      (∀eps>0,Tendsto (affineLeadingPhysicalEntropy F h eps) (𝓝[>] (0:ℝ))
        (𝓝 (-2*π/eps+affineLeadingShapeEntropy F h eps))) ∧
      Tendsto (fun eps:ℝ=>affineLeadingShapeEntropy F h eps/eps) (𝓝[>] (0:ℝ))
        (𝓝 (-(π/2*(∑'i,actualModeEnergy (n i) (positiveLeadingResponse (n i) (j i)))))) := by
  dsimp only
  have G:=infinite_closed_graph_physical H α O
  refine ⟨G,fun eps=>physical_graph_scale eps G,?_,infinite_affine_source_integrable H α G,
    fun eps P=>actual_affine_leading_cutoff _ G P,?_⟩
  · intro t T φ;rw [infinite_closed_force_on_chart n α j (Ioo_subset_Icc_self T) φ]
    exact infinite_closed_graph_jacobi_equation H α T φ
  · rw [←actual_infinite_parseval_energy H α O]
    exact affine_leading_entropy_coefficient _ G (infinite_actual_self_work H α O)

#print axioms full_area_integrated_quadratic_limit
#print axioms actual_infinite_leading_physical_entropy
end AdS4CFT3.DiskQES.Angular
