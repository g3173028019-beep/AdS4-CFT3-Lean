import AdS4CFT3.DiskQESAngularRegularStrongEulerCircularFlux

/-! # The nonlinear full-disk mean radial momentum equals the exact tail current

For the regular physical QES the radial momentum vanishes at the
axis because the physical radial weight tends to zero, the regular
inverse radial slope is bounded, and the exact Gram factor is
at least one. The actual circular mean therefore has zero axial
limit, fixing the integration constant of its true strong
zero-mode Euler equation. Even an arbitrarily nonuniform regular
solution has mean momentum equal to −ε∫ₜ¹⟨F⟩(s)ds. This
is the exact nonlinear counterpart of the natural radial
comparison current, and not a mode-linearization ansatz.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem actual_regular_radial_momentum_mean_axis_bound {R A : ℝ×ℝ→ℝ}
    (CR : Continuous R) (PR : CirclePeriodicGraph (compactChartGraph R)):
    ∃m≥0,∀t∈Ioo (0:ℝ) 1,
      |prescribedCircularMean (regularInverseRadialMomentum R A) t|≤m*radialWeight t := by
  obtain ⟨m,M,H⟩:=actual_regular_periodic_field_globally_bounded CR PR
  refine ⟨m,M,?_⟩
  intro t T
  have W:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  have K:∀φ,1≤gramRoot t (R (t,φ)) (A (t,φ)):=by
    intro φ
    unfold gramRoot
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right (K_nonneg T (R (t,φ)) (A (t,φ))))
  have B:∀φ,‖regularInverseRadialMomentum R A (t,φ)‖≤m*radialWeight t:=by
    intro φ
    unfold regularInverseRadialMomentum radialMomentum
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le (K φ)),abs_mul,abs_of_nonneg W.le]
    apply (div_le_iff₀ (zero_lt_one.trans_le (K φ))).mpr
    have A0:radialWeight t*|R (t,φ)|≤radialWeight t*m:=
      mul_le_mul_of_nonneg_left (H t (Ioo_subset_Icc_self T) φ) W.le
    have B0:m*radialWeight t≤m*radialWeight t*gramRoot t (R (t,φ)) (A (t,φ)):=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (K φ) (mul_nonneg M W.le)
    exact A0.trans (by rw [mul_comm (radialWeight t) m]; exact B0)
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π) (C:=m*radialWeight t)
    (f:=fun φ:ℝ=>regularInverseRadialMomentum R A (t,φ)) (fun φ _=>B φ)
  unfold prescribedCircularMean
  rw [abs_div,abs_of_pos two_pi_pos]
  apply (div_le_iff₀ two_pi_pos).mpr
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_pos two_pi_pos] using E

theorem actual_regular_radial_momentum_mean_axis_limit {R A : ℝ×ℝ→ℝ}
    (CR : Continuous R) (PR : CirclePeriodicGraph (compactChartGraph R)):
    Tendsto (prescribedCircularMean (regularInverseRadialMomentum R A)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  obtain ⟨m,M,H⟩:=actual_regular_radial_momentum_mean_axis_bound (A:=A) CR PR
  have C:ContinuousAt radialWeight 1:=by
    unfold radialWeight ang
    fun_prop (disch:=norm_num)
  have L:Tendsto (fun t=>m*radialWeight t) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have Q:Tendsto radialWeight (𝓝[<] (1:ℝ)) (𝓝 (radialWeight 1)):=C.tendsto.mono_left nhdsWithin_le_nhds
    simpa [radialWeight,ang] using Q.const_mul m
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ L
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t T
  simpa only [Real.norm_eq_abs] using H t T

theorem actual_regular_mean_radial_flux_tail_law {R A F : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A) (CF : Continuous F)
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A))
    (eps : ℝ)
    (L : ∀t∈Ioo (0:ℝ) 1,∀φ∈Ioo (0:ℝ) (2*π),
      deriv (fun s=>regularInverseRadialMomentum R A (s,φ)) t+
        deriv (fun η=>regularInverseAngularMomentum R A (t,η)) φ=eps*F (t,φ))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    prescribedCircularMean (regularInverseRadialMomentum R A) t=
      -eps*(∫s in t..1,prescribedCircularMean F s) := by
  let j:=prescribedCircularMean (regularInverseRadialMomentum R A)
  let k:=fun t:ℝ=> -eps*(∫s in t..1,prescribedCircularMean F s)
  have CC:=actual_prescribed_circular_mean_continuous CF
  have J:∀s∈Ioo (0:ℝ) 1,HasDerivAt j (eps*prescribedCircularMean F s) s:=
    fun s S=>actual_regular_strong_euler_mean_radial_flux CR CA CF PA PR eps S (L s S)
  have K:∀s:ℝ,HasDerivAt k (eps*prescribedCircularMean F s) s:=by
    intro s
    have I:IntervalIntegrable (prescribedCircularMean F) volume s 1:=CC.intervalIntegrable _ _
    have A:=intervalIntegral.integral_hasDerivAt_left I CC.stronglyMeasurable.stronglyMeasurableAtFilter CC.continuousAt
    exact (A.const_mul (-eps)).congr_deriv (by ring)
  let f:=fun s=>j s-k s
  have D:∀s∈Ioo (0:ℝ) 1,HasDerivAt f 0 s:=by
    intro s S;simpa only [sub_self] using (J s S).fun_sub (K s)
  have E:∀s∈Ioo (0:ℝ) 1,f s=f t:=by
    intro s S
    refine isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
      (fun v V=>(D v V).differentiableAt.differentiableWithinAt) (fun v V=>(D v V).deriv) S T
  have U:Tendsto j (𝓝[<] (1:ℝ)) (𝓝 0):=actual_regular_radial_momentum_mean_axis_limit CR.continuous PR
  have V:Tendsto k (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have W:Tendsto k (𝓝[<] (1:ℝ)) (𝓝 (k 1)):=(K 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [k,intervalIntegral.integral_same,mul_zero] using W
  have Q:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa only [sub_self] using U.sub V
  have Z:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f t)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s S
    exact (E s S).symm
  have T0:f t=0:=tendsto_nhds_unique Z Q
  exact sub_eq_zero.mp T0

#print axioms actual_regular_mean_radial_flux_tail_law
end AdS4CFT3.DiskQES.Angular
