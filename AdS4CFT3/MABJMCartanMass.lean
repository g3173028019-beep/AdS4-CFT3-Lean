import AdS4CFT3.MABJMCartanPotential
/-! Exact Hessian on all real traceless vector-scalar Cartan
directions at Warner. The full unequal-scalar potential is used,
and its nontrivial denominator is retained through the limit.
With kinetic metric 2/(1−t²)^2 on each scalar, and potential P/2
in UV-radius units, both physical traceless masses are −2. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem denBase_pos:0<denBase:=by
  have e:=denominator_exact 0 0 0
  simp [tripleDen] at e
  have h:0<1-warner^2:=by
    nlinarith [mul_pos (show 0<1+warner by linarith [warner_range.1]) (show 0<1-warner by linarith [warner_range.2])]
  rw [←e]
  positivity

theorem potential_base:numBase/denBase=potential warner (1/3):=by
  have n:=numerator_exact 0 0 0
  have d:=denominator_exact 0 0 0
  norm_num at n d
  rw [←n,←d]
  exact triple_symmetric (abs_lt.mpr ⟨warner_range.1,warner_range.2.trans (by norm_num)⟩) (by norm_num)

def cartanResidual (a b r:ℝ):ℝ:=
  (nRem a b r*denBase-numBase*dRem a b r)/((denBase+r^2*dRem a b r)*denBase)

theorem cartan_residual_continuous (a b:ℝ):ContinuousAt (cartanResidual a b) 0:=by
  have A:ContinuousAt (fun r:ℝ=>nRem a b r*denBase-numBase*dRem a b r) 0:=by unfold nRem dRem;fun_prop
  have B:ContinuousAt (fun r:ℝ=>(denBase+r^2*dRem a b r)*denBase) 0:=by unfold dRem;fun_prop
  exact A.div B (by norm_num [denBase_pos.ne'])

theorem cartan_limit (a b:ℝ):
    Tendsto (fun r=>(triplePotential (warner+a*r) (warner+b*r) (warner-(a+b)*r) (1/3)-
        potential warner (1/3))/r^2) (𝓝[≠] (0:ℝ)) (𝓝 (cartanResidual a b 0)):=by
  have lim: Tendsto (fun r=>denBase+r^2*dRem a b r) (𝓝[≠] (0:ℝ)) (𝓝 denBase):=by
    have c:ContinuousAt (fun r:ℝ=>denBase+r^2*dRem a b r) 0:=by unfold dRem;fun_prop
    simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:={0}ᶜ))
  apply ((cartan_residual_continuous a b).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:={0}ᶜ),lim.eventually (eventually_gt_nhds denBase_pos)] with r hr hd
  have hr':r≠0:=by simpa using hr
  unfold triplePotential
  rw [numerator_exact,denominator_exact,←potential_base]
  unfold cartanResidual
  rw [div_sub_div _ _ hd.ne' denBase_pos.ne',div_div]
  apply (div_eq_div_iff (mul_ne_zero hd.ne' denBase_pos.ne') (mul_ne_zero (mul_ne_zero hd.ne' denBase_pos.ne') (pow_ne_zero _ hr'))).mpr
  ring

theorem mass_coefficient (a b:ℝ):
    cartanResidual a b 0= -4*w0^2*chargeNorm a b (-a-b)/(1-warner^2)^2:=by
  have w:w0^2=3*sqrt 3/4:=ir_warp_square
  have t:sqrt 3=warner+2:=by unfold warner;ring
  rw [w,t]
  have h:0<1-warner^2:=by
    nlinarith [mul_pos (show 0<1+warner by linarith [warner_range.1]) (show 0<1-warner by linarith [warner_range.2])]
  have e:cartanResidual a b 0=(nRem a b 0*denBase-numBase*dRem a b 0)/denBase^2:=by
    unfold cartanResidual
    norm_num
    rw [pow_two]
  rw [e]
  apply (div_eq_div_iff (pow_ne_zero _ denBase_pos.ne') (pow_ne_zero _ h.ne')).mpr
  unfold nRem dRem denBase numBase cartanQ chargeNorm
  ring_nf
  -- polynomial reduction by t²+4t+1
  linear_combination (2048*(a^2+a*b+b^2)*(32*warner^4-97*warner^3+298*warner^2+1547*warner+398)/3)*warner_poly

def cartanMetric (a b:ℝ):ℝ:=2*chargeNorm a b (-a-b)/(1-warner^2)^2

theorem cartan_physical_mass (a b:ℝ)(h:cartanMetric a b≠0):
    Tendsto (fun r=>(triplePotential (warner+a*r) (warner+b*r) (warner-(a+b)*r) (1/3)-
        potential warner (1/3))/(r^2*cartanMetric a b*w0^2)) (𝓝[≠] (0:ℝ)) (𝓝 (-2)):=by
  have e:=cartan_limit a b
  rw [mass_coefficient] at e
  have l:=e.div_const (cartanMetric a b*w0^2)
  convert l using 1
  · funext r;ring
  · unfold cartanMetric at h ⊢
    have q:chargeNorm a b (-a-b)≠0:=by intro he;apply h;simp [he]
    have hh:1-warner^2≠0:=IR_domain.1.ne'
    field_simp [w0_positive.ne',q,hh]
    ring

#print axioms cartan_physical_mass
end AdS4CFT3.MABJM
