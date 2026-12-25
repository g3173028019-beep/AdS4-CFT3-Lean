import AdS4CFT3.TwistedABJMActualEqualAngleShortRangeKernel
import AdS4CFT3.TwistedABJMActualPrincipalPairWallTail
/-! # Physical short-range kernel uniformly up to the strict equal-angle wall

The true equal-angle pair potential has one radial bulk offset,
independent of the physical angular difference, because its
original angular force is exponentially small on the radial
tails even arbitrarily near the matter walls. After subtracting
the long-range radial step and adding exactly that common
constant, the kernel is nonnegative and at most 2e^{-|t|}
for every point strictly inside the actual chamber. The
bound does not use a uniform divisor margin. -/
noncomputable section
open scoped Classical Topology Interval
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter MeasureTheory intervalIntegral

def actualEqualShortKernel(t α:ℝ):ℝ:=
  actualPrincipalJointPairPotential actualEqualPrincipalAngles t α-max t 0+actualEqualCentralBulkConstant

theorem actual_equal_short_kernel_center(t:ℝ):
    actualEqualShortKernel t 0=actualEqualCentralShortKernel t:=actual_equal_central_pair_exact t

theorem actual_equal_short_kernel_radial_even(t α:ℝ)
    (A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    actualEqualShortKernel (-t) α=actualEqualShortKernel t α:=by
  have P:=actual_principal_pair_angle_difference_exact actualEqualPrincipalAngles t α actual_equal_zero_allowed A
  have Q:=actual_principal_pair_angle_difference_exact actualEqualPrincipalAngles (-t) α actual_equal_zero_allowed A
  have F:(∫u in (0:ℝ)..α,actualPrincipalRealMatter actualEqualPrincipalAngles (-t) u)=
      ∫u in (0:ℝ)..α,actualPrincipalRealMatter actualEqualPrincipalAngles t u:=by
    apply intervalIntegral.integral_congr
    intro u hu
    exact (actual_equal_angle_matter_radial_symmetry t u
      (actual_principal_allowed_angle_uIcc _ actual_equal_zero_allowed A hu)).2
  rw [F] at Q
  have c:=actual_equal_central_pair_exact t
  have d:=actual_equal_central_pair_exact (-t)
  have H:actualEqualCentralShortKernel (-t)=actualEqualCentralShortKernel t:=by simp [actualEqualCentralShortKernel]
  rw [H] at d
  unfold actualEqualShortKernel
  linarith

theorem actual_equal_short_kernel_positive_limit(α:ℝ)
    (A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    Tendsto (fun t=>actualPrincipalJointPairPotential actualEqualPrincipalAngles t α-t+actualEqualCentralBulkConstant)
      atTop (𝓝 0):=by
  have exp0:Tendsto (fun t:ℝ=>Real.exp (-t)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have E:∀ᶠ t:ℝ in atTop,Real.exp (-t)≤1/2:=
    (exp0.eventually (Iio_mem_nhds (by norm_num:(0:ℝ)<1/2))).mono fun _ h=>h.le
  have D:Tendsto (fun t:ℝ=>actualPrincipalJointPairPotential actualEqualPrincipalAngles t α-
    actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ (by simpa using exp0.const_mul (3:ℝ))
    filter_upwards [E,eventually_ge_atTop (0:ℝ)] with t te tp
    have K:=actual_principal_pair_angle_difference_uniform_tail actualEqualPrincipalAngles t α
      actual_equal_principal_angles_positive actual_equal_zero_allowed A (by rwa [abs_of_nonneg tp])
    rwa [abs_of_nonneg tp,←Real.norm_eq_abs] at K
  have K0:Tendsto (fun t:ℝ=>actualPrincipalJointPairPotential actualEqualPrincipalAngles t 0-t+actualEqualCentralBulkConstant)
      atTop (𝓝 0):=by
    apply squeeze_zero' _ _ (by simpa using exp0.const_mul (2:ℝ))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t tp
      rw [actual_equal_central_positive_pair_exact tp]
      exact (actual_equal_central_kernel_bounds t).1
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t tp
      rw [actual_equal_central_positive_pair_exact tp]
      simpa [abs_of_nonneg tp] using (actual_equal_central_kernel_bounds t).2
  convert D.add K0 using 1 <;> first | simp | (funext t;ring)

theorem actual_equal_short_kernel_positive_bounds {t α:ℝ}(T:0≤t)
    (A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    0≤actualEqualShortKernel t α∧actualEqualShortKernel t α≤2*Real.exp (-t):=by
  let f(u:ℝ):ℝ:=actualPrincipalJointPairPotential actualEqualPrincipalAngles u α-u+actualEqualCentralBulkConstant
  have J(u:ℝ):HasDerivAt f (actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α u-1) u:=by
    exact ((actual_principal_joint_pair_radial_deriv _ α u A).sub (hasDerivAt_id' u)).add_const _
  have S:actualPrincipalEdgeStrip actualEqualPrincipalAngles (actualFixedAngleLogPoint α 0):=
    (actual_allowed_angle_strip _ _ _).mpr A
  have f0:Tendsto f atTop (𝓝 0):=actual_equal_short_kernel_positive_limit α A
  have m:AntitoneOn f (Ici 0):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _=>(J u).continuousAt.continuousWithinAt)
      (fun u _=>(J u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(J u).deriv]
    exact (sub_neg.mpr (actual_fixed_angle_phase_occupancy_range _ _ actual_equal_principal_angles_balanced S u).2).le
  have l:0≤f t:=le_of_tendsto f0 ((eventually_ge_atTop t).mono fun u hu=>m T (T.trans hu) hu)
  let g(u:ℝ):ℝ:=f u-2*Real.exp (-u)
  have G(u:ℝ):HasDerivAt g (actualFixedAnglePhaseOccupancy actualEqualPrincipalAngles α u-1+2*Real.exp (-u)) u:=by
    have H:HasDerivAt (fun v:ℝ=>2*Real.exp (-v)) (-2*Real.exp (-u)) u:=by
      convert (((Real.hasDerivAt_exp (-u)).comp u ((hasDerivAt_id' u).neg)).const_mul 2) using 1 <;> first | (funext t; simp [Function.comp_def,mul_comm]) | ring
    convert (J u).sub H using 1 <;>ring
  have mg:MonotoneOn g (Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _=>(G u).continuousAt.continuousWithinAt)
      (fun u _=>(G u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(G u).deriv]
    linarith [actual_fixed_angle_phase_positive_tail_lower _ _ actual_equal_principal_angles_balanced S (interior_subset hu)]
  have ex:Tendsto (fun u:ℝ=>Real.exp (-u)) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have g0:Tendsto g atTop (𝓝 0):=by simpa [g] using f0.sub (ex.const_mul (2:ℝ))
  have u:g t≤0:=ge_of_tendsto g0 ((eventually_ge_atTop t).mono fun v hv=>mg T (T.trans hv) hv)
  unfold actualEqualShortKernel
  rw [max_eq_left T]
  exact ⟨l,by dsimp [g] at u;linarith⟩

theorem actual_equal_short_kernel_full_bounds(t α:ℝ)
    (A:α∈actualPrincipalAllowedAngles actualEqualPrincipalAngles):
    0≤actualEqualShortKernel t α∧actualEqualShortKernel t α≤2*Real.exp (-|t|):=by
  by_cases T:0≤t
  · rw [abs_of_nonneg T];exact actual_equal_short_kernel_positive_bounds T A
  · have P:0≤-t:=by linarith
    have E:=actual_equal_short_kernel_positive_bounds P A
    rwa [actual_equal_short_kernel_radial_even t α A,←abs_of_nonpos ((lt_of_not_ge T).le)] at E

#print axioms actual_equal_short_kernel_full_bounds
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
