import AdS4CFT3.HydroElectricRNFiniteKPolarVolterra
/-!
# Actual extremal RN optical phase for the physical polar pair

At zero temperature the lapse has a double horizon zero.
The compact tortoise phase is still a genuine differentiable
radial function at every exterior point. The exact double-zero
bound gives a stronger inverse-distance divergence, and the
phase modulus remains monotone for the closed causal half-plane,
including its oscillatory boundary.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open AdS4CFT3.Scalar.Thermal

lemma ext_f_exact (u:ℝ):f 3 u=(1-u)^2*(1+2*u+3*u^2):=by
  unfold f
  ring

lemma ext_f_pos {u:ℝ} (U:u∈Ico 0 1):0<f 3 u:=by
  rw [ext_f_exact]
  exact mul_pos (sq_pos_of_pos (sub_pos.mpr U.2)) (by positivity [U.1])

lemma ext_f_upper {u:ℝ} (U:u∈Ico 0 1):f 3 u≤6*(1-u)^2:=by
  rw [ext_f_exact]
  have h:u^2≤1:=by nlinarith [mul_nonneg U.1 (sub_nonneg.mpr U.2.le)]
  have h1:1+2*u+3*u^2≤6:=by linarith [U.2.le]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (1-u))).trans_eq (by ring)

lemma ext_depthD {u:ℝ} (U:u∈Ico 0 1):
    HasDerivAt (depth 3) (1/f 3 u) u:=by
  have m:Measurable (fun v:ℝ=>(f 3 v)⁻¹):=(show Continuous (f 3) by unfold f;fun_prop).measurable.inv
  rw [one_div]
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le U.1]
    intro v V
    exact ((fp_is_deriv 3 v).continuousAt.inv₀
      (ext_f_pos ⟨V.1,V.2.trans_lt U.2⟩).ne').continuousWithinAt
  · exact m.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact (fp_is_deriv 3 u).continuousAt.inv₀ (ext_f_pos U).ne'

/-- The extremal throat diverges at least as inverse distance,
rather than the logarithm of the nonextremal horizon. -/
theorem ext_depth_lower {u:ℝ} (U:u∈Ico 0 1):
    1/(6*(1-u))-1/6≤depth 3 u:=by
  let F:=fun v:ℝ=>depth 3 v-1/(6*(1-v))+1/6
  have D:∀t∈Ico (0:ℝ) 1,HasDerivAt F (1/f 3 t-1/(6*(1-t)^2)) t:=by
    intro t T
    have q:=((hasDerivAt_const t (1:ℝ)).fun_div
      (((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id' t)).const_mul 6)
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr T.2.ne')))
    apply (((ext_depthD T).fun_sub q).add_const (1/6)).congr_deriv
    field_simp [sub_ne_zero.mpr T.2.ne']
    ring
  have M:MonotoneOn F (Ico 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t T;exact (D t T).continuousAt.continuousWithinAt
    · intro t T;exact (D t (interior_subset T)).differentiableAt.differentiableWithinAt
    · intro t T
      have W:=interior_subset T
      rw [(D t W).deriv]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (ext_f_pos W) (ext_f_upper W))
  have h:=M (show (0:ℝ)∈Ico 0 1 by norm_num) U U.1
  have F0:F 0=0:=by norm_num [F,depth]
  rw [F0] at h
  unfold F at h
  linarith

theorem ext_depth_tip:Tendsto (depth 3) (𝓝[<](1:ℝ)) atTop:=by
  have t:Tendsto (fun u:ℝ=>(1-u)⁻¹) (𝓝[<](1:ℝ)) atTop:=
    tendsto_inv_nhdsGT_zero.comp distance_tip
  apply tendsto_atTop.2
  intro B
  filter_upwards [tendsto_atTop.1 t (6*B+1),Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u H U
  have Q:=ext_depth_lower ⟨U.1.le,U.2⟩
  have E:1/(6*(1-u))=(1-u)⁻¹/6:=by
    field_simp [sub_ne_zero.mpr U.2.ne']
  rw [E] at Q
  linarith

theorem ext_phase_decay {s:ℂ} (hs:0<s.re):
    Tendsto (phase 3 s) (𝓝[<](1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have E:=Real.tendsto_exp_atBot.comp (ext_depth_tip.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  simpa only [phase_norm,Function.comp_def] using E

lemma ext_phaseD {u:ℝ} (U:u∈Ico 0 1) (s:ℂ):
    HasDerivAt (phase 3 s) (-s*((f 3 u)⁻¹:ℝ)*phase 3 s u) u:=by
  apply ((((ext_depthD U).ofReal_comp).const_mul (-s)).cexp).congr_deriv
  simp only [one_div,phase]
  ring

lemma ext_phase_boundary (s:ℂ):
    Tendsto (phase 3 s) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have B:ContinuousAt (phase 3 s) (0:ℝ):=(ext_phaseD (by norm_num) s).continuousAt
  have Q:phase 3 s 0=1:=by simp [phase,depth]
  rw [←Q]
  exact B.tendsto.mono_left nhdsWithin_le_nhds

lemma ext_weightD {x:ℝ} (X:x∈Ioc 0 1) (s:ℂ):
    HasDerivAt (w 3 s) (w 3 s x*(2*s*((p 3 x)⁻¹:ℝ))) x:=by
  have r:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=
    ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have D:HasDerivAt (fun y:ℝ=>phase 3 (2*s) (1-y))
      ((-1:ℝ) • (-(2*s)*((f 3 (1-x))⁻¹:ℝ)*phase 3 (2*s) (1-x))) x:=
    (ext_phaseD (reverse_chart X) (2*s)).scomp x r
  apply D.congr_deriv
  unfold w p
  simp only [Complex.real_smul]
  push_cast
  ring

lemma ext_depth_reverse_anti:
    AntitoneOn (fun x:ℝ=>depth 3 (1-x)) (Ioc 0 1):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · intro x X
    exact ((ext_depthD (reverse_chart X)).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  · intro x X
    exact ((ext_depthD (reverse_chart (interior_subset X))).comp x
      ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x))).differentiableAt.differentiableWithinAt
  · intro x X
    have h:=interior_subset X
    have B:=((ext_depthD (reverse_chart h)).comp x
      ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x))).deriv
    change deriv (fun y:ℝ=>depth 3 (1-y)) x=_ at B
    rw [B]
    exact mul_nonpos_of_nonneg_of_nonpos
      (one_div_nonneg.mpr (ext_f_pos (reverse_chart h)).le) (by norm_num)

lemma ext_weight_order {s:ℂ} (S:0≤s.re):
    MonotoneOn (fun x=>‖w 3 s x‖) (Ioc 0 1):=by
  intro x X y Y xy
  dsimp only
  rw [weight_norm,weight_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (ext_depth_reverse_anti X Y xy) (by linarith))

lemma ext_load_continuous {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):
    ContinuousOn (loadP 3 K c) (Icc 0 1):=by
  have M:MapsTo (fun x:ℝ=>1-x) (Icc 0 1) (Icc 0 1):=
    fun x X=>⟨sub_nonneg.mpr X.2,sub_le_self _ X.1⟩
  have N:∀u∈Icc 0 1,denom K c u≠0:=fun u U=>
    let p:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    (p.1.trans_le p.2).ne'
  have F:Continuous (f 3):=by unfold f;fun_prop
  have D:Continuous (denom K c):=by unfold denom;fun_prop
  have P:Continuous (fp 3):=by unfold fp;fun_prop
  have C:ContinuousOn (potential 3 K c) (Icc 0 1):=
    ((continuousOn_const.sub (continuousOn_const.mul P.continuousOn)).div D.continuousOn N).add
    ((continuousOn_const.mul F.continuousOn).div (D.continuousOn.pow 2) (fun u U=>pow_ne_zero 2 (N u U)))
  exact Complex.continuous_ofReal.comp_continuousOn (C.comp (continuous_const.sub continuous_id).continuousOn M)

/-- An auxiliary linear coefficient is used *only* to reuse the
generic optical numerator integrability lemmas below. It is
not the physical extremal lapse and is not used in the wave
equation. The actual extremal one-integral Volterra kernel
will have no inverse principal coefficient. -/
theorem ext_weight_patch {K c:ℝ} {s:ℂ} (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re):
    ∃M:ℝ,Jost.Patch 0 1 1 M (w 3 s) (loadP 3 K c) id:=by
  have C:=ext_load_continuous K0 rt
  obtain ⟨M,H⟩:=isCompact_Icc.bddAbove_image C.norm
  refine ⟨max M 0,by norm_num,by norm_num,le_max_right _ _,?_,
    C.mono Ioc_subset_Icc_self,continuous_id.continuousOn,?_,ext_weight_order S,?_,?_⟩
  · intro x X;exact (ext_weightD X s).continuousAt.continuousWithinAt
  · intro x _;exact w_nonzero 3 s x
  · intro x X;exact (H ⟨x,⟨X.1.le,X.2⟩,rfl⟩).trans (le_max_left _ _)
  · intro x X;simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
