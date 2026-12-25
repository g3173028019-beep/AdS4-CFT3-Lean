import AdS4CFT3.DiskQESCovariantCompactDerivativeShift

/-! # Twice differentiated compact physical integrals

For a genuine compact parameter strip with continuous first
and second derivative data, use the exact already verified
dominated derivative at interior parameters to identify the
second derivative of the physical integral. This isolates the
analytic argument from the large explicit Lorentzian formulas.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

theorem covariant_compact_integrated_second {K : Set (ℝ×ℝ)}
    (HK : IsCompact K) {f g j : ℝ→ℝ×ℝ→ℝ} {δ : ℝ} (δ0 : 0<δ)
    (F:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>f z.1 z.2) (Icc (-δ) δ×ˢK))
    (G:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>g z.1 z.2) (Icc (-δ) δ×ˢK))
    (J:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>j z.1 z.2) (Icc (-δ) δ×ˢK))
    (E:∀v∈Icc (-δ) δ,∀x∈K,HasDerivAt (fun l=>f l x) (g v x) v)
    (E1:∀v∈Icc (-δ) δ,∀x∈K,HasDerivAt (fun l=>g l x) (j v x) v):
    HasDerivAt (fun s=>∫x in K,f s x ∂diskMeasure) (∫x in K,g 0 x ∂diskMeasure) 0 ∧
    HasDerivAt (deriv (fun s=>∫x in K,f s x ∂diskMeasure)) (∫x in K,j 0 x ∂diskMeasure) 0 ∧
    (∀ᶠv in 𝓝 (0:ℝ),DifferentiableAt ℝ (fun s=>∫x in K,f s x ∂diskMeasure) v) := by
  have H0:=covariant_compact_integrated_parameter_derivative HK (F:=f) (G:=g) δ0 F G E
  have H1:=covariant_compact_integrated_parameter_derivative HK (F:=g) (G:=j) δ0 G J E1
  refine ⟨H0,?_,?_⟩
  · apply H1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos δ0) δ0] with v W
    exact (covariant_compact_integrated_parameter_derivative_at HK (F:=f) (G:=g) W F G E).deriv
  · filter_upwards [Ioo_mem_nhds (neg_neg_of_pos δ0) δ0] with v W
    exact (covariant_compact_integrated_parameter_derivative_at HK (F:=f) (G:=g) W F G E).differentiableAt

#print axioms covariant_compact_integrated_second
end AdS4CFT3.DiskQES.Covariant
