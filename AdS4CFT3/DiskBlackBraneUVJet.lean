import AdS4CFT3.DiskBlackBraneUV

/-!
# Exact UV jets of the nonlinear thermal disk

With `P₀` the boundary momentum found by the force sum rule, the
nonlinear extremal has the expansion
`u = P₀ t³/3 + (P₀ - m/4)t⁵/5 + o(t⁵)`. All statements are actual
limits, at fixed, possibly non-small mass. The area density minus its
vacuum divergence starts with the universal term `m t/2`.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane
local notation "UV" => 𝓝[>] (0:ℝ)

theorem uv_e3 {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>exp (3*u t)) UV (𝓝 1) := by
  simpa [Function.comp_def] using (continuous_exp.tendsto (3*0)).comp ((uv_height s).const_mul 3)

theorem uv_load_scaled {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>load m t (u t)/t^3) UV (𝓝 m) := by
  have L := (uv_e3 s).const_mul m
  rw [mul_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  unfold load
  field_simp [ht.1.ne']

theorem uv_incline {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (incline p) UV (𝓝 1) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).add (uv_id.mul (uv_slope s hm))
  change Tendsto (incline p) UV (𝓝 (1+0*0)) at H
  simpa using H

theorem uv_sqrt_gram {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>sqrt (gram t (load m t (u t)) (p t))) UV (𝓝 1) := by
  simpa [Function.comp_def] using (continuous_sqrt.tendsto 1).comp (uv_gram s hm)

theorem uv_response_scaled {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>probeResponse m u p t/t) UV (𝓝 (1/2)) := by
  have num := ((uv_e3 s).mul uv_ang).mul ((uv_incline s hm).pow 2)
  have den := ((((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)).pow 2).const_mul 2).mul
    (uv_sqrt_gram s hm)
  have L := num.div den (by norm_num)
  norm_num at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  change exp (3*u t)*ang t*(incline p t)^2/
      (2*(1-load m t (u t))^2*sqrt (gram t (load m t (u t)) (p t)))=_
  unfold probeResponse massResponse incline
  field_simp [ht.1.ne'] <;> ring

theorem uv_flux_quadratic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(radialFlux m u p t-boundaryMomentum m u p)/t^2) UV (𝓝 (3*m/4)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=>3*m*probeResponse m u p t)
    (g':=fun t:ℝ=>2*t)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    have H := (s.equation t ht).sub_const (boundaryMomentum m u p)
    rwa [force_ward ht.1.ne'] at H
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).fun_pow 2 using 1 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact mul_ne_zero (by norm_num) ht.1.ne'
  · simpa using (radialFlux_boundary_limit s hm).sub_const (boundaryMomentum m u p)
  · simpa using uv_id.pow 2
  · have L := (uv_response_scaled s hm).const_mul (3*m/2)
    rw [show (3*m/2)*(1/2)=3*m/4 by ring] at L
    apply L.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    field_simp [ht.1.ne'] <;> ring

private theorem uv_gram_kinetic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>ang t*(p t)^2/t^3) UV (𝓝 0) := by
  have L := (uv_ang.mul ((uv_scaledSlope s hm).pow 2)).mul uv_id
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  field_simp [ht.1.ne'] <;> ring

theorem uv_gram_cubic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(gram t (load m t (u t)) (p t)-1)/t^3) UV (𝓝 m) := by
  have M := ((uv_ang.mul (uv_load_scaled s)).mul ((uv_incline s hm).pow 2)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)) (by norm_num)
  have L := (uv_gram_kinetic s hm).add M
  simp only [one_mul,one_pow,mul_one,sub_zero,div_one,zero_add] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  rw [gram_vacuum_plus (s.exterior t ⟨ht.1,ht.2.le⟩)]
  unfold incline
  change ang t * (p t)^2 / t^3 +
    ang t * (load m t (u t)/t^3) * (1+t*p t)^2/(1-load m t (u t)) = _
  field_simp [ht.1.ne',(sub_pos.mpr (s.exterior t ⟨ht.1,ht.2.le⟩)).ne'] <;> ring

theorem uv_norm_cubic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(sqrt (gram t (load m t (u t)) (p t))-1)/t^3) UV (𝓝 (m/2)) := by
  have L := (uv_gram_cubic s hm).div ((uv_sqrt_gram s hm).add_const 1) (by norm_num)
  norm_num only [one_add_one_eq_two] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  let g := gram t (load m t (u t)) (p t)
  have z : 0<g := path_gram_pos s ⟨ht.1,ht.2.le⟩
  have h : sqrt g+1≠0 := by positivity
  change ((g-1)/t^3)/(sqrt g+1)=(sqrt g-1)/t^3
  field_simp [ht.1.ne',h]
  nlinarith [sq_sqrt z.le]

theorem uv_norm_quadratic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(sqrt (gram t (load m t (u t)) (p t))-1)/t^2) UV (𝓝 0) := by
  have L := (uv_norm_cubic s hm).mul uv_id
  rw [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  field_simp [ht.1.ne'] <;> ring

theorem uv_A_quadratic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) :
    Tendsto (fun t=>(coeffA t (load m t (u t))-1)/t^2) UV (𝓝 (-1)) := by
  have K := (uv_ang.mul (uv_load s)).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (uv_load s)) (by norm_num)
  have L := K.sub_const 1
  simp only [mul_zero,sub_zero,div_one,zero_sub] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  simp only [Pi.div_apply]
  unfold coeffA taper ang
  field_simp [ht.1.ne',(sub_pos.mpr (s.exterior t ⟨ht.1,ht.2.le⟩)).ne'] <;> ring

theorem uv_slope_quartic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(p t-boundaryMomentum m u p*t^2)/t^4)
      UV (𝓝 (boundaryMomentum m u p - m/4)) := by
  let P := boundaryMomentum m u p
  have L := (((((uv_flux_quadratic s hm).mul (uv_sqrt_gram s hm)).add
    ((uv_norm_quadratic s hm).const_mul P)).sub (uv_B_scaled_four s)).sub
    ((uv_A_quadratic s).const_mul P)).div (uv_A s) (by norm_num)
  have E : ((3*m/4*1+P*0-m)-P*(-1))/1 = P-m/4 := by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  let k := load m t (u t)
  let Q := sqrt (gram t k (p t))
  have ex : k<1 := s.exterior t ⟨ht.1,ht.2.le⟩
  have h := legendre_scaledSlope ht ex (p t)
  change p t/t^2 = (radialFlux m u p t*Q-coeffB t k/t^2)/coeffA t k at h
  change (((radialFlux m u p t-P)/t^2*Q + P*((Q-1)/t^2) - coeffB t k/t^4)
    - P*((coeffA t k-1)/t^2))/coeffA t k = (p t-P*t^2)/t^4
  have eq := (eq_div_iff (coeffA_pos ht ex).ne').mp h
  field_simp [ht.1.ne'] at eq
  field_simp [ht.1.ne',(coeffA_pos ht ex).ne']
  linear_combination -eq

theorem uv_shape_quintic {m : ℝ} {u p : ℝ → ℝ} (s : Extremal m u p) (hm : 0≤m) :
    Tendsto (fun t=>(u t-(boundaryMomentum m u p/3)*t^3)/t^5)
      UV (𝓝 ((boundaryMomentum m u p-m/4)/5)) := by
  let P := boundaryMomentum m u p
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun t=>p t-P*t^2)
    (g':=fun t:ℝ=>5*t^4)
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    apply ((s.tangent t ht).fun_sub (((hasDerivAt_id' t).fun_pow 3).const_mul (P/3))).congr_deriv
    ring
  · exact Eventually.of_forall fun t => by
      convert (hasDerivAt_id' t).fun_pow 5 using 1 <;> norm_num
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 ht.1.ne')
  · simpa using (uv_height s).sub ((uv_id.pow 3).const_mul (P/3))
  · simpa using uv_id.pow 5
  · apply ((uv_slope_quartic s hm).div_const 5).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    field_simp [ht.1.ne'] <;> ring

#print axioms uv_response_scaled
#print axioms uv_norm_cubic
#print axioms uv_shape_quintic
end AdS4CFT3.DiskThermal.BlackBrane
