import AdS4CFT3.DiskQESCovariantCircularDivergence
import AdS4CFT3.DiskQESCovariantRegularLocalDivergence
import AdS4CFT3.DiskQESCovariantRegularAxisFlux

/-! # Exact radial circular flux from actual integrable interior source

For an actual local regular divergence equation the circular
source mean is integrable over the physical disk by Fubini,
even when the pointwise source is only interior-continuous.
The verified axial flux limit determines the full radial
tail primitive uniquely. The resulting true UV flux limit is
the negative full disk source average. This uses no automatic
smoothness or boundedness of the source at either endpoint.
-/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic

theorem actual_covariant_circular_mean_integrable {F : ℝ×ℝ→ℝ} (I : Integrable F diskMeasure):
    IntegrableOn (prescribedCircularMean F) (Ioo (0:ℝ) 1) volume := by
  unfold diskMeasure at I
  have E:=I.integral_prod_left.div_const (2*π)
  unfold prescribedCircularMean
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
  exact E

theorem actual_covariant_circular_mean_full_integral {F : ℝ×ℝ→ℝ} (I : Integrable F diskMeasure):
    (∫t in (0:ℝ)..1,prescribedCircularMean F t)=(∫x,F x ∂diskMeasure)/(2*π) := by
  unfold prescribedCircularMean diskMeasure
  unfold diskMeasure at I
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_div]
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le]
  rw [integral_prod _ I]

theorem actual_covariant_circular_mean_continuousAt {F : ℝ×ℝ→ℝ}
    (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (prescribedCircularMean F) t := by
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
  let F0:=fun x=>b x.1*F x
  have C0:Continuous F0:=(regular_covariant_source_collar_contDiff C b.contDiff BL BR BZ).continuous
  have E:prescribedCircularMean F=ᶠ[𝓝 t] prescribedCircularMean F0:=by
    filter_upwards [Metric.ball_mem_nhds t R0] with s S
    have X:b s=1:=b.one_of_mem_closedBall (Metric.mem_ball.mp S).le
    unfold F0 prescribedCircularMean
    simp only [X,one_mul]
  exact (actual_prescribed_circular_mean_continuous C0).continuousAt.congr_of_eventuallyEq E

theorem actual_covariant_circular_tail_source {F : ℝ×ℝ→ℝ}
    (I : Integrable F diskMeasure) (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun s=> -(∫v in s..1,prescribedCircularMean F v)) (prescribedCircularMean F t) t := by
  have I0:=actual_covariant_circular_mean_integrable I
  have J0:IntervalIntegrable (prescribedCircularMean F) volume t 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le T.2.le).mpr (I0.mono_set (Ioo_subset_Ioo_left T.1.le))
  have M:StronglyMeasurableAtFilter (prescribedCircularMean F) (𝓝 t):=
    ⟨Ioo (0:ℝ) 1,Ioo_mem_nhds T.1 T.2,I0.aestronglyMeasurable⟩
  have E:=intervalIntegral.integral_hasDerivAt_left J0 M (actual_covariant_circular_mean_continuousAt C T)
  simpa only [neg_neg] using E.fun_neg

theorem actual_covariant_circular_tail_continuousOn {F : ℝ×ℝ→ℝ} (I : Integrable F diskMeasure):
    ContinuousOn (fun s=> -(∫v in s..1,prescribedCircularMean F v)) (Icc (0:ℝ) 1) := by
  have J:IntegrableOn (prescribedCircularMean F) (Icc (0:ℝ) 1) volume:=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr (actual_covariant_circular_mean_integrable I)
  rw [←uIcc_of_le zero_le_one] at J ⊢
  exact (intervalIntegral.continuousOn_primitive_interval_left J).neg

theorem actual_covariant_circular_tail_law {J F : ℝ×ℝ→ℝ}
    (I : Integrable F diskMeasure) (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    (L : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (prescribedCircularMean J) (prescribedCircularMean F t) t)
    (A : Tendsto (prescribedCircularMean J) (𝓝[<] (1:ℝ)) (𝓝 0))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    prescribedCircularMean J t= -(∫s in t..1,prescribedCircularMean F s) := by
  let j:=prescribedCircularMean J
  let k:=fun t:ℝ=> -(∫s in t..1,prescribedCircularMean F s)
  let f:=fun s=>j s-k s
  have E0:∀s∈Ioo (0:ℝ) 1,HasDerivAt f 0 s:=by
    intro s S
    simpa only [sub_self] using (L s S).fun_sub (actual_covariant_circular_tail_source I C S)
  have E:∀s∈Ioo (0:ℝ) 1,f s=f t:=by
    intro s S
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
      (fun v V=>(E0 v V).differentiableAt.differentiableWithinAt) (fun v V=>(E0 v V).deriv) S T
  have H0:𝓝[<] (1:ℝ)≤𝓝[Icc (0:ℝ) 1] 1:=by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s S
    exact Ioo_subset_Icc_self S
  have Y:Tendsto k (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have W:ContinuousWithinAt k (Icc (0:ℝ) 1) 1:=actual_covariant_circular_tail_continuousOn I 1 ⟨zero_le_one,le_rfl⟩
    simpa only [k,intervalIntegral.integral_same,neg_zero] using W.mono_left H0
  have Q:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [sub_self] using A.sub Y
  have Z:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f t)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s S
    exact (E s S).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique Z Q)

theorem actual_covariant_circular_uv_flux_limit {J F : ℝ×ℝ→ℝ}
    (I : Integrable F diskMeasure) (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 2 F x)
    (L : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (prescribedCircularMean J) (prescribedCircularMean F t) t)
    (A : Tendsto (prescribedCircularMean J) (𝓝[<] (1:ℝ)) (𝓝 0)):
    Tendsto (prescribedCircularMean J) (𝓝[>] (0:ℝ)) (𝓝 (-(∫x,F x ∂diskMeasure)/(2*π))) := by
  let k:=fun t:ℝ=> -(∫s in t..1,prescribedCircularMean F s)
  have H0:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0:=by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s S
    exact Ioo_subset_Icc_self S
  have W:ContinuousWithinAt k (Icc (0:ℝ) 1) 0:=actual_covariant_circular_tail_continuousOn I 0 ⟨le_rfl,zero_le_one⟩
  have V:Tendsto k (𝓝[>] (0:ℝ)) (𝓝 (k 0)):=W.mono_left H0
  have E:k 0= -(∫x,F x ∂diskMeasure)/(2*π):=by unfold k;rw [actual_covariant_circular_mean_full_integral I];ring
  rw [E] at V
  apply V.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
  exact (actual_covariant_circular_tail_law I C L A T).symm

#print axioms actual_covariant_circular_tail_law
#print axioms actual_covariant_circular_uv_flux_limit
end AdS4CFT3.DiskQES.Covariant
