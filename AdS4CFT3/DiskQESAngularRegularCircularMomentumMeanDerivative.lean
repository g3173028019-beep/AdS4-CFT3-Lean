import AdS4CFT3.DiskQESAngularRegularOptimumUVBoundaryMomentum

/-! # Actual differentiable circular mean of regular physical chart fields

The derivative of a genuine C¹ periodic chart field's circular mean
is its actual mean radial partial, by compact angular dominated
differentiation. The circular mean of an angular partial is exactly
zero by the genuine periodic seam condition. This is the
calculus needed for the exact interacting nonlinear QES mean
radial flux law (the zero angular mode), without replacing its
nonlinear momenta by the linearized area force.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_regular_circular_mean_hasDerivAt {J : ℝ×ℝ→ℝ} (C : ContDiff ℝ 1 J) (t : ℝ):
    HasDerivAt (prescribedCircularMean J) (prescribedCircularMean (compactChartPartialR J) t) t := by
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun s φ:ℝ=>J (s,φ)
  let g:=fun s φ:ℝ=>compactChartPartialR J (s,φ)
  have JC:=C.continuous
  have GC:Continuous (compactChartPartialR J):=(actual_chart_partial_continuous_of_c1 C).1
  obtain ⟨m,H⟩:=(isCompact_Icc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn
    (s:=Icc (t-1) (t+1)×ˢ Icc (0:ℝ) (2*π)) GC.continuousOn
  have FC:∀s:ℝ,Continuous (f s):=fun s=>JC.comp (continuous_const.prodMk continuous_id)
  have VC:Continuous (g t):=GC.comp (continuous_const.prodMk continuous_id)
  have FI:Integrable (f t) μ:=(FC t).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have GD:∀ᵐφ ∂μ,∀s∈Ioo (t-1) (t+1),HasDerivAt (fun x=>f x φ) (g s φ) s:=
    ae_of_all _ fun φ s _=>actual_chart_radial_hasDerivAt C s φ
  have GB:∀ᵐφ ∂μ,∀s∈Ioo (t-1) (t+1),‖g s φ‖≤m:=by
    unfold μ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ Φ
    intro s S
    exact H (s,φ) ⟨Ioo_subset_Icc_self S,Ioc_subset_Icc_self Φ⟩
  have BI:Integrable (fun _:ℝ=>m) μ:=by unfold μ;exact integrable_const _
  obtain ⟨_,L⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=f) (F':=g) (bound:=fun _=>m)
    (Ioo_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (Eventually.of_forall fun s=>(FC s).aestronglyMeasurable) FI VC.aestronglyMeasurable GB BI GD
  have E:(fun s=> (∫φ,f s φ ∂μ)/(2*π))=prescribedCircularMean J:=by
    funext s;unfold μ f prescribedCircularMean
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have R:(∫φ,g t φ ∂μ)/(2*π)=prescribedCircularMean (compactChartPartialR J) t:=by
    unfold μ g prescribedCircularMean
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  rw [←E,←R]
  exact L.div_const _

theorem actual_regular_circular_mean_angular_partial_zero {K : ℝ×ℝ→ℝ}
    (C : ContDiff ℝ 1 K) (P : CirclePeriodicGraph (compactChartGraph K)) (t : ℝ):
    prescribedCircularMean (compactChartPartialA K) t=0 := by
  have D:Continuous (fun φ:ℝ=>compactChartPartialA K (t,φ)):=
    (actual_chart_partial_continuous_of_c1 C).2.comp (continuous_const.prodMk continuous_id)
  unfold prescribedCircularMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _=>actual_chart_angular_hasDerivAt C t φ)
    (D.intervalIntegrable _ _)]
  have K0:K (t,2*π)=K (t,0):=by simpa only [zero_add,compactChartGraph] using P t 0
  rw [K0,sub_self,zero_div]

#print axioms actual_regular_circular_mean_hasDerivAt
end AdS4CFT3.DiskQES.Angular
