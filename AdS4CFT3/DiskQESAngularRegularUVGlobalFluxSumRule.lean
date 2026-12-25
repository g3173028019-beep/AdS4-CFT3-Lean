import AdS4CFT3.DiskQESAngularRegularMeanRadialTailLaw

/-! # Global UV momentum and normalizable response sum rule

The exact normalizable response at each angle is one third of the
finite physical radial momentum there. Their circular mean is
fixed by the exact nonlinear tail law and the vanishing axial
radial momentum. Actual dominated convergence of the angular
integral is justified by the derived quadratic radial slope bound;
no interchange of an unproved boundary limit is used. Hence
the mean normalizable coefficient is −ε/3 times the actual
integrated circular mean of the independently prescribed affine
source, for the regular strong QES class.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_regular_inverse_mean_radial_momentum_uv_limit {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 2 R) (CA : ContDiff ℝ 2 A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0):
    Tendsto (prescribedCircularMean (regularInverseRadialMomentum R A)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)/(2*π))) := by
  obtain ⟨m,M,H⟩:=actual_regular_inverse_radial_quadratic_bound S CR Z
  let μ:=volume.restrict (Ioc (0:ℝ) (2*π))
  let f:=fun t φ:ℝ=>regularInverseRadialMomentum R A (t,φ)
  let g:=fun φ:ℝ=>iteratedDeriv 2 (fun t=>R (t,φ)) 0/2
  have B:∀t∈Ioo (0:ℝ) 1,∀φ,‖f t φ‖≤m:=by
    intro t T φ
    have W:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have K:1≤gramRoot t (R (t,φ)) (A (t,φ)):=by
      unfold gramRoot
      calc
        (1:ℝ)=sqrt 1:=sqrt_one.symm
        _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg T (R (t,φ)) (A (t,φ))))
    unfold f regularInverseRadialMomentum radialMomentum
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le K),abs_mul,abs_of_nonneg W.le]
    apply (div_le_iff₀ (zero_lt_one.trans_le K)).mpr
    have Q:radialWeight t*|R (t,φ)|≤radialWeight t*(m*t^2):=
      mul_le_mul_of_nonneg_left (H t (Ioo_subset_Icc_self T) φ) W.le
    have U:radialWeight t*(m*t^2)=m*ang t:=by unfold radialWeight;field_simp [T.1.ne']
    rw [U] at Q
    have V:ang t≤1:=by unfold ang;linarith only [sq_nonneg t]
    have B0:m*ang t≤m:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left V M
    exact Q.trans (B0.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left K M))
  have C (t:ℝ):Measurable (f t):=by
    unfold f regularInverseRadialMomentum radialMomentum gramRoot K
    have M1:Measurable (fun φ:ℝ=>R (t,φ)):=(CR.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have M2:Measurable (fun φ:ℝ=>A (t,φ)):=(CA.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have E:Measurable (fun φ:ℝ=>1+(ang t*(R (t,φ))^2+(A (t,φ))^2/ang t)):=
      measurable_const.add ((measurable_const.mul (M1.pow_const (2:ℕ))).add ((M2.pow_const (2:ℕ)).div_const _))
    exact (measurable_const.mul M1).div (continuous_sqrt.measurable.comp E)
  have L:Tendsto (fun t=>∫φ,f t φ ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫φ,g φ ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (F:=f) (fun _=>m)
    · exact Eventually.of_forall fun t=>(C t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
      exact ae_of_all _ fun φ=>B t T φ
    · unfold μ;exact integrable_const _
    · exact ae_of_all _ fun φ=>actual_regular_inverse_radial_momentum_uv_limit S CR CA Z φ
  have E:(fun t=> (∫φ,f t φ ∂μ)/(2*π))=prescribedCircularMean (regularInverseRadialMomentum R A):=by
    funext t
    unfold μ f prescribedCircularMean
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have G:(∫φ,g φ ∂μ)=∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/2:=by
    unfold μ g
    rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have D:=L.div_const (2*π)
  rw [G,E] at D
  exact D

theorem actual_regular_qes_global_uv_flux_sum_rule {u : DiskEnergyHilbert} {R A F : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    (Z : ∀φ,compactChartPartialR R (0,φ)=0) (CF : Continuous F) (eps : ℝ)
    (L : ∀t∈Ioo (0:ℝ) 1,∀φ∈Ioo (0:ℝ) (2*π),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ)):
    (∫φ in (0:ℝ)..2*π,iteratedDeriv 2 (fun t=>R (t,φ)) 0/2)/(2*π)=
      -eps*(∫t in (0:ℝ)..1,prescribedCircularMean F t) := by
  have U:=actual_regular_inverse_mean_radial_momentum_uv_limit S (CR.of_le (by decide)) (CA.of_le (by decide)) Z
  have CC:=actual_prescribed_circular_mean_continuous CF
  let k:=fun t:ℝ=> -eps*(∫s in t..1,prescribedCircularMean F s)
  have C0:ContinuousAt k 0:=by
    have I:IntervalIntegrable (prescribedCircularMean F) volume 0 1:=CC.intervalIntegrable _ _
    have A:=intervalIntegral.integral_hasDerivAt_left I CC.stronglyMeasurable.stronglyMeasurableAtFilter CC.continuousAt
    exact (A.const_mul (-eps)).continuousAt
  have B:Tendsto k (𝓝[>] (0:ℝ)) (𝓝 (k 0)):=C0.tendsto.mono_left nhdsWithin_le_nhds
  have E:k=ᶠ[𝓝[>] (0:ℝ)] prescribedCircularMean (regularInverseRadialMomentum R A):=by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t T
    exact (actual_regular_mean_radial_flux_tail_law CR CA CF S.radialPeriodic S.angularPeriodic eps L T).symm
  exact tendsto_nhds_unique U (B.congr' E)

#print axioms actual_regular_qes_global_uv_flux_sum_rule
end AdS4CFT3.DiskQES.Angular
