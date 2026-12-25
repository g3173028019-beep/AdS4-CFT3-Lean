import AdS4CFT3.DiskQESCovariantAxisPointwiseBounds
import AdS4CFT3.DiskQESAngularRegularMeanRadialTailLaw

/-! # Actual coupled axial flux vanishing

The finite-energy regular two-normal model has bounded radial
jets, linearly vanishing angular jets at the axis and bounded
redshift. The true nonlinear axial estimates therefore apply on
one common late-depth interval, uniformly around the whole
circle. Both literal radial normal momentum means tend to
zero at the axis. In particular no arbitrary integration
constant may be inserted into an actual coupled circular
Euler flux law.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT

set_option maxHeartbeats 500000 in
theorem actual_regular_covariant_axis_uniform_radial_momenta {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    ∃δ>0,∃C≥0,∀t∈Ioo (1-δ) 1,∀φ,
      |regularSpatialMomentumR H P Q R A (t,φ)|≤C*(1-t) ∧
      |regularTemporalMomentumR H P Q R A (t,φ)|≤C*(1-t) := by
  obtain ⟨_,_,_,_,ZQ,ZA⟩:=actual_regular_covariant_normal_traces H0 M
  obtain ⟨p,p0,PB⟩:=actual_regular_periodic_field_globally_bounded M.spatialRadialSmooth.continuous M.spatialRadialPeriodic
  obtain ⟨r,r0,RB⟩:=actual_regular_periodic_field_globally_bounded M.temporalRadialSmooth.continuous M.temporalRadialPeriodic
  obtain ⟨q,q0,QB⟩:=actual_regular_axis_zero_field_linear_bound (M.spatialAngularSmooth.of_le (by decide)) M.spatialAngularPeriodic ZQ
  obtain ⟨a,a0,AB⟩:=actual_regular_axis_zero_field_linear_bound (M.temporalAngularSmooth.of_le (by decide)) M.temporalAngularPeriodic ZA
  obtain ⟨b,b0,HB⟩:=actual_regular_periodic_field_globally_bounded M.heightSmooth.continuous M.heightPeriodic
  let m:=1+p+r+q+a+(exp b)^2
  have m0:0<m:=by unfold m;positivity
  let c:=m*(3*m^2+4*m^4)
  have c0:0≤c:=by unfold c;positivity
  let δ:=min (1/2) (1/(2*(1+c)))
  have δ0:0<δ:=lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  let C:=8*(2*m+2*m^4)+8*m*(2*m+2*m^3)
  have C0:0≤C:=by unfold C;positivity
  refine ⟨δ,δ0,C,C0,?_⟩
  intro t T φ
  have T0:t∈Ioo (1/2:ℝ) 1:=by
    have L:δ≤1/2:=min_le_left _ _
    exact ⟨by linarith only [L,T.1],T.2⟩
  have T1:t∈Ioo (0:ℝ) 1:=⟨by linarith only [T0.1],T0.2⟩
  have T2:t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self T1
  have PB0:|P (t,φ)|≤m:=(PB t T2 φ).trans (by unfold m;linarith only [r0,q0,a0,sq_nonneg (exp b)])
  have RB0:|R (t,φ)|≤m:=(RB t T2 φ).trans (by unfold m;linarith only [p0,q0,a0,sq_nonneg (exp b)])
  have QB0:|Q (t,φ)|≤m*(1-t):=(QB t T2 φ).trans (mul_le_mul_of_nonneg_right
    (by unfold m;linarith only [p0,r0,a0,sq_nonneg (exp b)]) (sub_nonneg.mpr T2.2))
  have AB0:|A (t,φ)|≤m*(1-t):=(AB t T2 φ).trans (mul_le_mul_of_nonneg_right
    (by unfold m;linarith only [p0,r0,q0,sq_nonneg (exp b)]) (sub_nonneg.mpr T2.2))
  have HB0:redshift (H (t,φ))≤m:=by
    have E:exp (-(H (t,φ)))≤exp b:=exp_le_exp.mpr (by linarith only [(abs_le.mp (HB t T2 φ)).1])
    have L: redshift (H (t,φ))≤(exp b)^2:=pow_le_pow_left₀ (exp_nonneg _) E 2
    exact L.trans (by unfold m;linarith only [p0,r0,q0,a0])
  have D:=covariant_axis_determinant_lower T1 m0.le HB0 PB0 QB0 RB0 AB0
  have G:1-t≤1/(2*(1+c)):= (by linarith only [T.1] : 1-t≤δ).trans (min_le_right _ _)
  have J:(1-t)*(2*(1+c))≤1:= (le_div_iff₀ (show 0<2*(1+c) by positivity)).mp G
  have J0:c*(1-t)≤1/2:=by
    have X:c*(1-t)≤(1+c)*(1-t):=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sub_nonneg.mpr T.2.le)
    have Y:(1-t)*(2*(1+c))=2*((1+c)*(1-t)):=by ring
    rw [Y] at J
    linarith only [X,J]
  have D0:(1/2:ℝ)≤determinant t (H (t,φ)) (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ)):=by
    change 1-c*(1-t)≤determinant t (H (t,φ)) (P (t,φ)) (Q (t,φ)) (R (t,φ)) (A (t,φ)) at D
    linarith only [D,J0]
  obtain ⟨X,Y⟩:=covariant_axis_radial_momenta_bound T0 m0.le HB0 PB0 QB0 RB0 AB0 D0
  have C1:8*(2*m+2*m^4)≤C:=le_add_of_nonneg_right (by positivity)
  have C2:8*m*(2*m+2*m^3)≤C:=le_add_of_nonneg_left (by positivity)
  exact ⟨X.trans (mul_le_mul_of_nonneg_right C1 (sub_nonneg.mpr T.2.le)),
    Y.trans (mul_le_mul_of_nonneg_right C2 (sub_nonneg.mpr T.2.le))⟩

theorem actual_circular_flux_axis_limit_of_uniform_bound {J : ℝ×ℝ→ℝ} {δ C : ℝ}
    (δ0 : 0<δ) (C0 : 0≤C)
    (G : ∀t∈Ioo (1-δ) 1,∀φ,|J (t,φ)|≤C*(1-t)):
    Tendsto (prescribedCircularMean J) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have L:Tendsto (fun t:ℝ=>C*(1-t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have W:Tendsto (fun t:ℝ=>C*(1-t)) (𝓝 1) (𝓝 (C*(1-1))) := by
      exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
    simpa only [sub_self,mul_zero] using W.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsLT (show 1-δ<1 by linarith only [δ0])] with t T
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π) (C:=C*(1-t))
    (f:=fun φ:ℝ=>J (t,φ)) (fun φ _=>by simpa only [Real.norm_eq_abs] using G t T φ)
  unfold prescribedCircularMean
  rw [Real.norm_eq_abs,abs_div,abs_of_pos two_pi_pos]
  apply (div_le_iff₀ two_pi_pos).mpr
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos two_pi_pos] using E

theorem actual_regular_covariant_circular_axis_flux_zero {h : ℝ→ℝ→ℝ} (H0 : PhysicalFiniteGraph h)
    {u : DiskEnergyHilbert} {H P Q R A : ℝ×ℝ→ℝ} (M : RegularTemporalChartModel h u H P Q R A):
    Tendsto (prescribedCircularMean (regularSpatialMomentumR H P Q R A)) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (prescribedCircularMean (regularTemporalMomentumR H P Q R A)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨δ,δ0,C,C0,D⟩:=actual_regular_covariant_axis_uniform_radial_momenta H0 M
  exact ⟨actual_circular_flux_axis_limit_of_uniform_bound δ0 C0 (fun t T φ=>(D t T φ).1),
    actual_circular_flux_axis_limit_of_uniform_bound δ0 C0 (fun t T φ=>(D t T φ).2)⟩

#print axioms actual_regular_covariant_circular_axis_flux_zero
end AdS4CFT3.DiskQES.Covariant
