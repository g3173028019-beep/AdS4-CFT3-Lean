import AdS4CFT3.DiskQESAngularRegularUVGlobalFluxSumRule

/-! # Actual angularly averaged cubic height response of the regular strong QES

The genuine normalizable UV coefficient is a physical shape-height
observable. The derived uniform cubic bound permits taking the
angular average of the exact h/t³ limit. The exact global boundary
momentum sum rule then fixes this mean coefficient to minus ε/3
times the integrated mean source, even in the nonlinear and
angularly nonuniform regular QES class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_regular_inverse_mean_height_uv_limit {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    Tendsto (fun t=>prescribedCircularMean (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) t/t^3) (𝓝[>] (0:ℝ))
      (𝓝 ((∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/6)/(2*π))) := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_primitive_cubic_trace S CR Z
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun t φ:ℝ=>anchoredRegularPhysicalPrimitive R t φ/t^3
  let g:=fun φ:ℝ=>iteratedDeriv 2 (fun t=>R (t,φ)) 0/6
  have B:∀t∈Ioo (0:ℝ) 1,∀φ,‖f t φ‖≤m:=by
    intro t T φ
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos T.1 3)]
    exact (div_le_iff₀ (pow_pos T.1 3)).mpr (H t (Ioo_subset_Icc_self T) φ)
  have C (t:ℝ):Continuous (f t):=
    ((anchored_regular_primitive_continuous CR.continuous).comp (continuous_const.prodMk continuous_id)).div_const _
  have L:Tendsto (fun t=>∫φ,f t φ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫φ,g φ ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (fun _=>m)
    · exact Eventually.of_forall fun t=>(C t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
      exact ae_of_all _ fun φ=>B t T φ
    · unfold μ;exact integrable_const _
    · exact ae_of_all _ fun φ=>actual_regular_inverse_primitive_uv_coefficient S CR Z φ
  have E:(fun t=> (∫φ,f t φ ∂μ)/(2*π))=
      (fun t=>prescribedCircularMean (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) t/t^3):=by
    funext t
    unfold μ f prescribedCircularMean
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π),integral_div];ring
  have G:(∫φ,g φ ∂μ)=∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/6:=by
    unfold μ g
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have D:=L.div_const (2*π)
  rw [G,E] at D
  exact D

theorem actual_regular_qes_mean_normalizable_height_response {u : DiskEnergyHilbert} {R A F : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (CF : Continuous F) (eps : ℝ)
    (L : ∀t∈Ioo (0:ℝ) 1,∀φ∈Ioo (0:ℝ) (2*π),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ)):
    Tendsto (fun t=>prescribedCircularMean (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2) t/t^3)
      (𝓝[>] (0:ℝ)) (𝓝 (-(eps/3)*(∫t in (0:ℝ)..1,prescribedCircularMean F t))) := by
  have U:=actual_regular_inverse_mean_height_uv_limit S (CR.of_le (by decide)) Z
  have B:=actual_regular_qes_global_uv_flux_sum_rule S CR CA Z CF eps L
  rw [intervalIntegral.integral_div] at U B
  have Q:(∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0)/6/(2*π)=
    -(eps/3)*(∫t in (0:ℝ)..1,prescribedCircularMean F t):=by linear_combination B/3
  exact Q ▸ U

#print axioms actual_regular_qes_mean_normalizable_height_response
end AdS4CFT3.DiskQES.Angular
