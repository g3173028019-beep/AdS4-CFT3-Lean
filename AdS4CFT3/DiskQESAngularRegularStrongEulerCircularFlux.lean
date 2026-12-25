import AdS4CFT3.DiskQESAngularRegularCircularMomentumMeanDerivative

/-! # Exact mean radial nonlinear momentum equation

For an actual regular full disk QES, angular integration of its
literal strong Euler equation annihilates the angular flux by
periodicity. Local momentum collars justify the necessary
differentiation under the compact circle integral even though
the physical momenta need not extend smoothly to the endpoints.
Thus the actual circular mean radial flux obeys
d⟨J⟩/dt=ε⟨F⟩, a nonperturbative zero-mode statement.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_regular_strong_euler_mean_radial_flux {R A F : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A) (CF : Continuous F)
    (PA : CirclePeriodicGraph (compactChartGraph A)) (PR : CirclePeriodicGraph (compactChartGraph R))
    (eps : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (L : ∀φ∈Ioo (0:ℝ) (2*π),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ)):
    HasDerivAt (prescribedCircularMean (regularInverseRadialMomentum R A))
      (eps*prescribedCircularMean F t) t := by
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
  let J0:=fun x=>b x.1*regularInverseRadialMomentum R A x
  let K0:=fun x=>b x.1*regularInverseAngularMomentum R A x
  have CJ:ContDiff ℝ 3 J0:=regular_inverse_momentum_collar_contDiff
    (fun _ X=>(regular_inverse_momenta_contDiffAt CR CA X).1) b.contDiff BL BR BZ
  have CK:ContDiff ℝ 3 K0:=regular_inverse_momentum_collar_contDiff
    (fun _ X=>(regular_inverse_momenta_contDiffAt CR CA X).2) b.contDiff BL BR BZ
  obtain ⟨PJ,PK⟩:=regular_inverse_momenta_periodic PR PA
  have P2:CirclePeriodicGraph (compactChartGraph K0):=by
    intro s η;change b s*regularInverseAngularMomentum R A (s,η+2*π)=b s*regularInverseAngularMomentum R A (s,η)
    rw [show regularInverseAngularMomentum R A (s,η+2*π)=regularInverseAngularMomentum R A (s,η) from PK s η]
  have B1:b t=1:=b.one_of_mem_closedBall (Metric.mem_closedBall_self R0.le)
  have JM:prescribedCircularMean J0=ᶠ[𝓝 t] prescribedCircularMean (regularInverseRadialMomentum R A):=by
    filter_upwards [Metric.ball_mem_nhds t R0] with s S
    have V:b s=1:=b.one_of_mem_closedBall (Metric.mem_ball.mp S).le
    unfold prescribedCircularMean J0
    simp only [V,one_mul]
  have Jd:∀φ,compactChartPartialR J0 (t,φ)=deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t:=by
    intro φ
    rw [←actual_chart_radial_partial_of_c1 (CJ.of_le (by decide))]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Metric.ball_mem_nhds t R0] with s S
    have V:b s=1:=b.one_of_mem_closedBall (Metric.mem_ball.mp S).le
    unfold J0;rw [V,one_mul]
  have Kd:∀φ,compactChartPartialA K0 (t,φ)=deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ:=by
    intro φ
    rw [←actual_chart_angular_partial_of_c1 (CK.of_le (by decide))]
    rw [show (fun η=>K0 (t,η))=(fun η=>regularInverseAngularMomentum R A (t,η)) from funext fun η=>by unfold K0;rw [B1,one_mul] ]
  have P:(∫φ in (0:ℝ)..2*π,compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ))=
      ∫φ in (0:ℝ)..2*π,eps*F (t,φ):=by
    have C:Continuous (fun φ:ℝ=>compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)):=
      (((actual_chart_partial_continuous_of_c1 (CJ.of_le (by decide))).1.comp (continuous_const.prodMk continuous_id)).add
        ((actual_chart_partial_continuous_of_c1 (CK.of_le (by decide))).2.comp (continuous_const.prodMk continuous_id)))
    have CC:Continuous (fun φ:ℝ=>eps*F (t,φ)):=continuous_const.mul (CF.comp (continuous_const.prodMk continuous_id))
    have Q:IsClosed {φ:ℝ | compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=eps*F (t,φ)}:=isClosed_eq C CC
    have X:closure (Ioo (0:ℝ) (2*π))⊆{φ:ℝ | compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=eps*F (t,φ)}:=
      closure_minimal (fun φ Φ=>by change compactChartPartialR J0 (t,φ)+compactChartPartialA K0 (t,φ)=eps*F (t,φ);rw [Jd,Kd];exact L φ Φ) Q
    rw [closure_Ioo (ne_of_lt two_pi_pos)] at X
    apply intervalIntegral.integral_congr
    intro φ Φ
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*π)] at Φ
    exact X Φ
  have I1:IntervalIntegrable (fun φ:ℝ=>compactChartPartialR J0 (t,φ)) volume 0 (2*π):=
    ((actual_chart_partial_continuous_of_c1 (CJ.of_le (by decide))).1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have I2:IntervalIntegrable (fun φ:ℝ=>compactChartPartialA K0 (t,φ)) volume 0 (2*π):=
    ((actual_chart_partial_continuous_of_c1 (CK.of_le (by decide))).2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add I1 I2,intervalIntegral.integral_const_mul] at P
  have D:prescribedCircularMean (compactChartPartialR J0) t+prescribedCircularMean (compactChartPartialA K0) t=eps*prescribedCircularMean F t:=by
    unfold prescribedCircularMean
    linear_combination P/(2*π)
  rw [actual_regular_circular_mean_angular_partial_zero (CK.of_le (by decide)) P2,add_zero] at D
  have E:=actual_regular_circular_mean_hasDerivAt (CJ.of_le (by decide)) t
  rw [D] at E
  exact E.congr_of_eventuallyEq JM.symm

#print axioms actual_regular_strong_euler_mean_radial_flux
end AdS4CFT3.DiskQES.Angular
