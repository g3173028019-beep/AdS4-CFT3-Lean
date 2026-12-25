import AdS4CFT3.DiskQESAngularRegularCircularMomentumMeanDerivative

/-! # Actual circular mean Euler law for local regular two-normal currents

The true full periodic chart divergence, even with a source
that is only continuous on the physical interior, integrates
to the derivative of the true radial circular flux. A
compact collar justifies differentiation and the literal
periodic angular derivative integrates to zero. This common
calculation applies to the coupled spatial and temporal
normal equations including the explicit redshift height source.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic

theorem actual_covariant_circular_divergence {J K F : ℝ×ℝ→ℝ}
    (CR : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 3 J x)
    (CK0 : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 3 K x)
    (CF : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContinuousAt F x)
    (PK : CirclePeriodicGraph (compactChartGraph K))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (L : ∀φ∈Ioo (0:ℝ) (2*π),
      deriv (fun s=>J (s,φ)) t+deriv (fun η=>K (t,η)) φ=F (t,φ)):
    HasDerivAt (prescribedCircularMean J) (prescribedCircularMean F t) t := by
  let r:=min t (1-t)/4
  have R0:0<r:=div_pos (lt_min T.1 (sub_pos.mpr T.2)) (by norm_num)
  have R1:4*r≤t:=by unfold r;have B:=min_le_left t (1-t);linarith only [B]
  have R2:4*r≤1-t:=by unfold r;have B:=min_le_right t (1-t);linarith only [B]
  let b:ContDiffBump t:=⟨r,2*r,R0,by linarith only [R0]⟩
  have BL:0<t-2*r:=by linarith only [R0,R1]
  have BR:t+2*r<1:=by linarith only [R0,R2]
  have BZ:∀s∉Icc (t-2*r) (t+2*r),b s=0:=by
    intro s S
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    by_contra! B
    exact S ⟨by linarith only [(abs_lt.mp B).1],by linarith only [(abs_lt.mp B).2]⟩
  let J0:=fun x=>b x.1*J x
  let K0:=fun x=>b x.1*K x
  have CJ:ContDiff ℝ 3 J0:=regular_inverse_momentum_collar_contDiff
    CR b.contDiff BL BR BZ
  have CK:ContDiff ℝ 3 K0:=regular_inverse_momentum_collar_contDiff
    CK0 b.contDiff BL BR BZ
  have P2:CirclePeriodicGraph (compactChartGraph K0):=by
    intro s η;change b s*K (s,η+2*π)=b s*K (s,η)
    rw [show K (s,η+2*π)=K (s,η) from PK s η]
  have B1:b t=1:=b.one_of_mem_closedBall (Metric.mem_closedBall_self R0.le)
  have JM:prescribedCircularMean J0=ᶠ[𝓝 t] prescribedCircularMean (J):=by
    filter_upwards [Metric.ball_mem_nhds t R0] with s S
    have V:b s=1:=b.one_of_mem_closedBall (Metric.mem_ball.mp S).le
    unfold prescribedCircularMean J0
    simp only [V,one_mul]
  have Jd:∀φ,compactChartPartialR J0 (t,φ)=deriv (fun s=>J (s,φ)) t:=by
    intro φ
    rw [←actual_chart_radial_partial_of_c1 (CJ.of_le (by decide))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds t R0] with s S
    have V:b s=1:=b.one_of_mem_closedBall (Metric.mem_ball.mp S).le
    unfold J0;rw [V,one_mul]
  have Kd:∀φ,compactChartPartialA K0 (t,φ)=deriv (fun η=>K (t,η)) φ:=by
    intro φ
    rw [←actual_chart_angular_partial_of_c1 (CK.of_le (by decide))]
    rw [show (fun η=>K0 (t,η))=(fun η=>K (t,η)) from funext fun η=>by unfold K0;rw [B1,one_mul] ]
  have P:(∫φ in (0:ℝ)..2*π,compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ))=
      ∫φ in (0:ℝ)..2*π,F (t,φ):=by
    have C:Continuous (fun φ:ℝ=>compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)):=
      (((actual_chart_partial_continuous_of_c1 (CJ.of_le (by decide))).1.comp (continuous_const.prodMk continuous_id)).add
        ((actual_chart_partial_continuous_of_c1 (CK.of_le (by decide))).2.comp (continuous_const.prodMk continuous_id)))
    have CC:Continuous (fun φ:ℝ=>F (t,φ)):=by
        rw [continuous_iff_continuousAt]
        intro η
        exact (CF (t,η) T).comp (continuous_const.prodMk continuous_id).continuousAt
    have Q:IsClosed {φ:ℝ | compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=F (t,φ)}:=isClosed_eq C CC
    have X:closure (Ioo (0:ℝ) (2*π))⊆{φ:ℝ | compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=F (t,φ)}:=
      closure_minimal (fun φ Φ=>by change compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=F (t,φ);rw [Jd,Kd];exact L φ Φ) Q
    rw [closure_Ioo (ne_of_lt two_pi_pos)] at X
    apply intervalIntegral.integral_congr
    intro φ Φ
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*π)] at Φ
    exact X Φ
  have I1:IntervalIntegrable (fun φ:ℝ=>compactChartPartialR J0 (t,φ)) volume 0 (2*π):=
    ((actual_chart_partial_continuous_of_c1 (CJ.of_le (by decide))).1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have I2:IntervalIntegrable (fun φ:ℝ=>compactChartPartialA K0 (t,φ)) volume 0 (2*π):=
    ((actual_chart_partial_continuous_of_c1 (CK.of_le (by decide))).2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add I1 I2] at P
  have D:prescribedCircularMean (compactChartPartialR J0) t+prescribedCircularMean (compactChartPartialA K0) t=prescribedCircularMean F t:=by
    unfold prescribedCircularMean
    linear_combination P/(2*π)
  rw [actual_regular_circular_mean_angular_partial_zero (CK.of_le (by decide)) P2,add_zero] at D
  have E:=actual_regular_circular_mean_hasDerivAt (CJ.of_le (by decide)) t
  rw [D] at E
  exact E.congr_of_eventuallyEq JM.symm

#print axioms actual_covariant_circular_divergence
end AdS4CFT3.DiskQES.Covariant
