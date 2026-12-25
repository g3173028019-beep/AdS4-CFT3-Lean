import AdS4CFT3.DiskQESCovariantChartHessianContinuity
import AdS4CFT3.DiskQESCovariantCompactSecondIntegral

/-! # Exact integrated compact physical normal Hessian -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

set_option maxHeartbeats 400000 in
theorem actual_covariant_compact_chart_second_derivative {H P Q R A ψ χ : ℝ×ℝ→ℝ}
    (CH : Continuous H) (CP : Continuous P) (CQ : Continuous Q) (CR : Continuous R) (CA : Continuous A)
    (Cψ : ContDiff ℝ 2 ψ) (Cχ : ContDiff ℝ 2 χ) {a b : ℝ} (A0 : 0<a) (B0 : b<1)
    (D : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→0<determinant x.1 (H x) (P x) (Q x) (R x) (A x)):
    let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
    let f:=fun s=>∫x in K,covariantChartLineArea H P Q R A ψ χ (s,x) ∂diskMeasure
    HasDerivAt f (∫x in K,covariantChartLineDerivative H P Q R A ψ χ (0,x) ∂diskMeasure) 0 ∧
    HasDerivAt (deriv f) (∫x in K,covariantChartLineHessian H P Q R A ψ χ (0,x) ∂diskMeasure) 0 ∧
    (∀ᶠv in 𝓝 (0:ℝ),DifferentiableAt ℝ f v) := by
  dsimp only
  let K:=Icc a b×ˢIcc (0:ℝ) (2*π)
  let O:={z:ℝ×(ℝ×ℝ)|z.2.1∈Ioo (0:ℝ) 1}
  have HK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have HO:IsOpen O:=isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  have T:∀x∈K,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A0.trans_le X.1.1,X.1.2.trans_lt B0⟩
  have CD:∀z∈O,ContinuousAt (covariantChartLineDeterminant H P Q R A ψ χ) z:=
    fun _ Z=>covariant_chart_line_det_continuousAt CH CP CQ CR CA Cψ Cχ Z
  have D0:∀x∈K,(0,x)∈O ∧ 0<covariantChartLineDeterminant H P Q R A ψ χ (0,x):=by
    intro x X
    exact ⟨T x X,by rw [covariant_chart_line_zero_det];exact D x (T x X)⟩
  obtain ⟨δ,δ0,V⟩:=covariant_compact_positive_parameter_strip HK HO CD D0
  let f:ℝ→ℝ×ℝ→ℝ:=fun v x=>covariantChartLineArea H P Q R A ψ χ (v,x)
  let g:ℝ→ℝ×ℝ→ℝ:=fun v x=>covariantChartLineDerivative H P Q R A ψ χ (v,x)
  let j:ℝ→ℝ×ℝ→ℝ:=fun v x=>covariantChartLineHessian H P Q R A ψ χ (v,x)
  have F:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>f z.1 z.2) (Icc (-δ) δ×ˢK):=
    fun z Z=>(covariant_chart_line_area_continuousAt CH CP CQ CR CA Cψ Cχ (z:=z) (T z.2 Z.2)).continuousWithinAt
  have G:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>g z.1 z.2) (Icc (-δ) δ×ˢK):=
    fun z Z=>(covariant_chart_line_derivative_continuousAt CH CP CQ CR CA Cψ Cχ (z:=z) (T z.2 Z.2)
      (V z.1 Z.1 z.2 Z.2).2).continuousWithinAt
  have J:ContinuousOn (fun z:ℝ×(ℝ×ℝ)=>j z.1 z.2) (Icc (-δ) δ×ˢK):=
    fun z Z=>(covariant_chart_line_hessian_continuousAt CH CP CQ CR CA Cψ Cχ (z:=z) (T z.2 Z.2)
      (V z.1 Z.1 z.2 Z.2).2).continuousWithinAt
  have E:∀v∈Icc (-δ) δ,∀x∈K,HasDerivAt (fun l=>f l x) (g v x) v:=by
    intro v W x X
    exact covariant_normal_area_line_variation_at (T x X) (H x) (P x) (Q x) (R x) (A x)
      (ψ x) (compactChartPartialR ψ x) (compactChartPartialA ψ x)
      (compactChartPartialR χ x) (compactChartPartialA χ x) v (V v W x X).2
  have E1:∀v∈Icc (-δ) δ,∀x∈K,HasDerivAt (fun l=>g l x) (j v x) v:=by
    intro v W x X
    exact covariant_normal_first_density_line_derivative (T x X) (H x) (P x) (Q x) (R x) (A x)
      (ψ x) (compactChartPartialR ψ x) (compactChartPartialA ψ x)
      (compactChartPartialR χ x) (compactChartPartialA χ x) v (V v W x X).2
  change HasDerivAt (fun s=>∫x in K,f s x ∂diskMeasure) (∫x in K,g 0 x ∂diskMeasure) 0 ∧
    HasDerivAt (deriv (fun s=>∫x in K,f s x ∂diskMeasure)) (∫x in K,j 0 x ∂diskMeasure) 0 ∧
    (∀ᶠv in 𝓝 (0:ℝ),DifferentiableAt ℝ (fun s=>∫x in K,f s x ∂diskMeasure) v)
  exact covariant_compact_integrated_second HK δ0 F G J E E1

#print axioms actual_covariant_compact_chart_second_derivative
end AdS4CFT3.DiskQES.Covariant
