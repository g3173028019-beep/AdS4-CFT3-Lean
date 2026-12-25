import AdS4CFT3.DiskThermalFirstLaw
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set MeasureTheory Filter
open scoped Topology

def quotient (m t:ℝ):ℝ:=t*(1-t^2)/((1-m*t^3)*(sqrt ((1-m*t^5)/(1-m*t^3))+1))
def finiteArea (m:ℝ):ℝ:=∫t in Ioo (0:ℝ) 1,finiteDensity m t

theorem quotient_factor {m t:ℝ}(ht:t∈Ioo 0 1)(hm:|m|<1):
    finiteDensity m t=m*quotient m t:=by
  have fm:0<1-m*t^3:=by
    have h:=mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self m) hm) (pow_pos ht.1 3)
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : 3≠0)]
  have f5:0<1-m*t^5:=by
    have h:=mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self m) hm) (pow_pos ht.1 5)
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : 5≠0)]
  set S:=sqrt ((1-m*t^5)/(1-m*t^3))
  have sq:S^2=(1-m*t^5)/(1-m*t^3):=sq_sqrt (div_pos f5 fm).le
  have sp:0<S+1:=by positivity
  unfold finiteDensity quotient
  change (S-1)/t^2=m*(t*(1-t^2)/((1-m*t^3)*(S+1)))
  field_simp [fm.ne',sp.ne',ht.1.ne']
  have eq:= (eq_div_iff fm.ne').mp sq
  apply (eq_div_iff (show 1-t^3*m≠0 by rw [mul_comm];exact fm.ne')).mpr
  nlinarith

theorem quotient_bounded {m t:ℝ}(ht:t∈Ioo 0 1)(hm:|m|<1/2):
    ‖quotient m t‖≤2:=by
  have fm:1/2<1-m*t^3:=by
    have h:=mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self m) hm) (pow_pos ht.1 3)
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : 3≠0)]
  have n:0≤t*(1-t^2):=mul_nonneg ht.1.le (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le))
  have p:t*(1-t^2)≤1:=by nlinarith [pow_nonneg ht.1.le 3,ht.2.le]
  have sp:0≤sqrt ((1-m*t^5)/(1-m*t^3)):=sqrt_nonneg _
  have D:0<(1-m*t^3)*(sqrt ((1-m*t^5)/(1-m*t^3))+1):=by
    apply mul_pos <;>linarith
  unfold quotient
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg n D.le)]
  apply (div_le_iff₀ D).mpr
  nlinarith [mul_nonneg (show 0≤1-m*t^3 by linarith) sp]

theorem quotient_limit {t:ℝ}(ht:t∈Ioo 0 1):
    Tendsto (fun m=>quotient m t) (𝓝 0) (𝓝 (variation t)):=by
  have c:ContinuousAt (fun m:ℝ=>quotient m t) 0:=by unfold quotient;fun_prop (disch:=norm_num)
  have h:=c.tendsto
  have q:quotient 0 t=variation t:=by unfold quotient variation;norm_num
  rw [q] at h;exact h

theorem variation_integral:(∫t in Ioo (0:ℝ) 1,variation t)=1/8:=by
  have h:IntervalIntegrable variation volume 0 1:=((show Continuous variation by unfold variation;fun_prop).continuousOn.intervalIntegrable)
  have f:ContinuousOn (fun t:ℝ=>t^2/4-t^4/8) (Icc 0 1):=by fun_prop
  have d(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt (fun t:ℝ=>t^2/4-t^4/8) (variation t) t:=by
    convert (((hasDerivAt_id' t).pow 2).div_const 4).sub (((hasDerivAt_id' t).pow 4).div_const 8) using 1 <;> unfold variation <;>ring
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one f d h
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at eq
  norm_num at eq
  exact eq

theorem finiteArea_derivative:HasDerivAt finiteArea (1/8) 0:=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=quotient) (f:=variation) (fun _=> (2:ℝ))
    (Eventually.of_forall fun m=>(show Measurable (quotient m) by unfold quotient;fun_prop).aestronglyMeasurable)
    (by filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ)<0 by norm_num) (show (0:ℝ)<1/2 by norm_num)] with m hm
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact quotient_bounded ht (abs_lt.mpr hm))
    (by dsimp [μ];simp)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht;exact quotient_limit ht)
  change Tendsto (fun m=>∫t in Ioo (0:ℝ) 1,quotient m t) (𝓝 0) (𝓝 _) at H
  rw [variation_integral] at H
  have f0:finiteArea 0=0:=by unfold finiteArea finiteDensity;simp
  rw [hasDerivAt_iff_tendsto_slope]
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show -(1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num))] with m hm hM
  have nz:m≠0:=hm
  have e:finiteArea m=m*(∫t in Ioo (0:ℝ) 1,quotient m t):=by
    unfold finiteArea
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht;exact quotient_factor ht (abs_lt.mpr hM)
  rw [_root_.slope_def_field,f0,sub_zero,e]
  field_simp [nz] <;>ring

#print axioms finiteArea_derivative
end AdS4CFT3.DiskThermal
