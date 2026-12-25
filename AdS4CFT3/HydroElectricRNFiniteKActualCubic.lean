import AdS4CFT3.HydroElectricRNFiniteKUVWard
import AdS4CFT3.ThermalHairJostOscillatoryTip
/-!
# True cubic metric normalizable coefficients, not merely derivative jets

A controlled derivative remainder gives the actual integrated
near-boundary cubic coefficient. The proof uses the one-sided
radial mean-value bound, valid for complex-valued fields, rather
than assuming convergence of a formal Taylor series or l'Hôpital
for complex functions. Combined with the momentum Ward identity,
this is the actual normalizable metric field data at finite k.
-/
noncomputable section
open Set Real Complex Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
open AdS4CFT3.Scalar.Thermal

lemma complex_cubic_limit {F D:ℝ→ℂ} {F0 a2 b:ℂ}
    (L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 F0))
    (J:∀u∈Ioo (0:ℝ) 1,HasDerivAt F (D u) u)
    (E:Tendsto (fun u:ℝ=>(D u-a2*(u:ℂ))/(u:ℂ)^2) (𝓝[>](0:ℝ)) (𝓝 (3*b))):
    Tendsto (fun u:ℝ=>(F u-F0-a2*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 b):=by
  let R:=fun u:ℝ=>F u-F0-a2*(u:ℂ)^2/2-b*(u:ℂ)^3
  let Rd:=fun u:ℝ=>D u-a2*(u:ℂ)-3*b*(u:ℂ)^2
  let e:=fun u:ℝ=>(D u-a2*(u:ℂ))/(u:ℂ)^2-3*b
  have T:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have q:Tendsto Complex.ofReal (𝓝[>](0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero] using q
  have R0:Tendsto R (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:=(((L.sub_const F0).sub (((T.pow 2).const_mul a2).div_const 2)).sub ((T.pow 3).const_mul b))
    simpa [R] using H
  have E0:Tendsto e (𝓝[>](0:ℝ)) (𝓝 0):=by simpa [e] using E.sub_const (3*b)
  have DR:∀u∈Ioo (0:ℝ) 1,HasDerivAt R (Rd u) u:=by
    intro u U
    have d:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
    apply ((((J u U).sub_const F0).fun_sub (((d.fun_pow 2).const_mul a2).div_const 2)).fun_sub
      ((d.fun_pow 3).const_mul b)).congr_deriv
    unfold Rd;ring
  have mul_e:∀v:ℝ,0<v→Rd v=(v:ℂ)^2*e v:=by
    intro v V
    have p:(v:ℂ)≠0:=ofReal_ne_zero.mpr V.ne'
    unfold Rd e;field_simp [p] <;>ring
  have Z:Tendsto (fun u:ℝ=>R u/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have B:=E0.norm.eventually_lt_const (show ‖(0:ℂ)‖<ε/2 by simpa using half_pos ep)
    obtain ⟨δ,δp,M⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp B
    filter_upwards [Ioo_mem_nhdsGT (lt_min δp (show (0:ℝ)<1 by norm_num))] with u U
    have uδ:=U.2.trans_le (min_le_left _ _)
    have u1:=U.2.trans_le (min_le_right _ _)
    have cap:∀v∈Ioc (0:ℝ) u,‖Rd v‖≤u^2*(ε/2):=by
      intro v V
      rw [mul_e v V.1,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos V.1]
      exact mul_le_mul (pow_le_pow_left₀ V.1.le V.2 2)
        (le_of_lt (M ⟨V.1,V.2.trans uδ.le⟩)) (norm_nonneg _) (sq_nonneg _)
    have H:=Jost.radial_mvt U.1 R0 (fun v V=>DR v ⟨V.1,V.2.trans_lt u1⟩) cap
    rw [dist_zero_right,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos U.1]
    apply lt_of_le_of_lt _ (half_lt_self ep)
    apply (div_le_iff₀ (pow_pos U.1 3)).mpr
    nlinarith only [H]
  have z:=Z.add_const b
  rw [zero_add] at z
  apply z.congr'
  filter_upwards [self_mem_nhdsWithin] with u (U:0<u)
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.ne'
  unfold R;field_simp [u0] <;>ring

lemma space_readout_limit {a:ℝ} {s X0:ℂ} {Y:ℝ→ℂ} (ha:0≤a) (hot:a<3)
    (C:ContinuousOn Y (Ico 0 1)):
    Tendsto (spaceField a s X0 Y) (𝓝[>](0:ℝ)) (𝓝 X0):=by
  have K:=spaceSlopeC (s:=s) ha hot C
  have integ:IntervalIntegrable (spaceSlope a s Y) volume (0:ℝ) (1/2):=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le (by norm_num:(0:ℝ)≤1/2)]
    exact K.mono (fun u U=>⟨U.1,U.2.trans_lt (by norm_num)⟩)
  have H:=intervalIntegral.continuousOn_primitive_interval' integ left_mem_uIcc
  have h:ContinuousWithinAt (spaceField a s X0 Y) (Icc 0 (1/2)) 0:=by
    have e:ContinuousOn (spaceField a s X0 Y) (Icc 0 (1/2)):=by
      rw [uIcc_of_le (by norm_num:(0:ℝ)≤1/2)] at H
      exact continuousOn_const.add H
    exact e 0 (by norm_num)
  have mem:Icc (0:ℝ) (1/2)∈𝓝[>](0:ℝ):=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1/2)) Ioo_subset_Icc_self
  have p:=h.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr mem))
  simpa [spaceField] using p

theorem time_readout_limit {a k:ℝ} {s T0 X0:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (C:ContinuousOn Y (Icc 0 1))
    (E:ContinuousOn D (Icc 0 1)) (src:Y 0=(k:ℂ)*T0+ω s*X0):
    Tendsto (timeField a k s X0 (fieldSch a s Y) (momSch a s Y D))
      (𝓝[>](0:ℝ)) (𝓝 T0):=by
  have o:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have q:Tendsto Complex.ofReal (𝓝[>](0:ℝ)) (𝓝 ((0:ℝ):ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_zero] using q
  have y:Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
    change Tendsto (fun u=>phase a s u*Y u) _ _
    simpa using (phase_boundary ha hot s).mul (end_left C)
  have p:=boundary_mom_limit (s:=s) ha hot C E
  have z:Tendsto (Z a (fieldSch a s Y) (momSch a s Y D)) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
    change Tendsto (fun u=>(f a u:ℂ)*fieldSch a s Y u-(u:ℂ)*momSch a s Y D u) _ _
    simpa using (boundary_F (a:=a)).mul y |>.sub (o.mul p)
  have X:=space_readout_limit (s:=s) (X0:=X0) ha hot (fieldSch_cont (s:=s) ha hot C)
  have H: (Y 0-ω s*X0)/(k:ℂ)=T0:=by rw [src];field_simp [ofReal_ne_zero.mpr hk] <;>ring
  rw [←H]
  exact (z.sub (X.const_mul (ω s))).div_const (k:ℂ)

theorem actual_cubic_pair {a k n:ℝ} {s T0 X0:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0)
    (M:MixedEF a (k^2) (k*n) s Y DY A DA)
    (src:Y 0=(k:ℂ)*T0+ω s*X0):
    let YS:=fieldSch a s Y
    let AS:=fieldSch a s A
    let P:=momSch a s Y DY
    Tendsto (fun u:ℝ=>(timeField a k s X0 YS P u-T0+(k:ℂ)*Y 0*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (timeCubic k n s Y DY A)) ∧
    Tendsto (fun u:ℝ=>(spaceField a s X0 YS u-X0-ω s*Y 0*(u:ℂ)^2/2)/(u:ℂ)^3)
      (𝓝[>](0:ℝ)) (𝓝 (spaceCubic s Y DY)):=by
  dsimp only
  have S:=mixedSchwarz ha hot M
  have C:=fieldSch_cont (s:=s) ha hot M.fieldC
  have TD:=complex_cubic_limit (time_readout_limit (s:=s) (T0:=T0) (X0:=X0) ha hot hk M.fieldC M.shearC src)
    (fun u U=>timeFieldD ha hot hk S C U)
    (a2:= -(k:ℂ)*Y 0) (b:=timeCubic k n s Y DY A) ?_
  · have SD:=complex_cubic_limit (space_readout_limit (s:=s) (X0:=X0) ha hot C)
      (fun u U=>spaceFieldD ha hot C U)
      (a2:=ω s*Y 0) (b:=spaceCubic s Y DY) ?_
    · refine ⟨TD.congr' ?_,SD⟩
      filter_upwards with u;ring
    · apply (space_derivative_readout ha hot M).congr'
      filter_upwards with u;ring
  · apply (time_derivative_readout ha hot M).congr'
    filter_upwards with u;push_cast;ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
