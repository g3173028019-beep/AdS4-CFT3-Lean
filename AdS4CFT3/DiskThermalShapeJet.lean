import AdS4CFT3.DiskThermalShape
/-! Exact second-order metric jet along any linear radial deformation;
the expansion is derived from the actual blackening denominator. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Filter Set MeasureTheory
open scoped Topology
def firstRad (t:ℝ):ℝ:=(1-t^2)*t^3
def secondRad (t v p:ℝ):ℝ:=(1-t^2)*p^2+firstRad t*(3*v+2*t*p+t^3)
def factor (t v p m:ℝ):ℝ:=exp (3*m*v)*(1+t*m*p)^2/shapeBlack m t (m*v)
def radial (t v p m:ℝ):ℝ:=shapeRadicand m t (m*v) (m*p)

theorem factor_derivative (t v p:ℝ):
    HasDerivAt (factor t v p) (3*v+2*t*p+t^3) 0:=by
  have A:HasDerivAt (fun m:ℝ=>exp (3*m*v)) (3*v) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul 3).mul_const v).exp) using 1 <;>norm_num
  have B:HasDerivAt (fun m:ℝ=>(1+t*m*p)^2) (2*t*p) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul t).mul_const p).const_add 1).pow 2 using 1 <;>norm_num <;>ring
  have D:HasDerivAt (fun m:ℝ=>shapeBlack m t (m*v)) (-t^3) 0:=by
    unfold shapeBlack
    convert ((((hasDerivAt_id' (0:ℝ)).fun_mul A).mul_const (t^3)).const_sub 1) using 1
    · funext m
      change 1-m*exp (3*(m*v))*t^3=1-(m*exp (3*m*v))*t^3
      rw [show 3*(m*v)=3*m*v by ring]
    · norm_num
  unfold factor
  convert (A.fun_mul B).fun_div D (by norm_num [shapeBlack]) using 1
  norm_num [shapeBlack] <;>ring

theorem factor_zero (t v p:ℝ):factor t v p 0=1:=by simp [factor,shapeBlack]
theorem radial_split {t v p m:ℝ}(hf:shapeBlack m t (m*v)≠0):
    radial t v p m=1+m^2*(1-t^2)*p^2+m*firstRad t*factor t v p m:=by
  unfold radial shapeRadicand firstRad factor
  set F:=shapeBlack m t (m*v)
  have eq:F=1-m*exp (3*(m*v))*t^3:=rfl
  field_simp [hf]
  rw [eq]
  rw [show m*3*v=3*(m*v) by ring]
  ring

theorem shapeBlack_near_zero (t v:ℝ):
    ∀ᶠ m:ℝ in 𝓝 0,0<shapeBlack m t (m*v):=by
  have h:ContinuousAt (fun m:ℝ=>shapeBlack m t (m*v)) 0:=by unfold shapeBlack;fun_prop
  exact h.tendsto.eventually (eventually_gt_nhds (by norm_num [shapeBlack]))

theorem factor_quotient_limit (t v p:ℝ):
    Tendsto (fun m=>(factor t v p m-1)/m) (𝓝[≠]0) (𝓝 (3*v+2*t*p+t^3)):=by
  have h:=hasDerivAt_iff_tendsto_slope.mp (factor_derivative t v p)
  have eq:_root_.slope (factor t v p) 0=(fun m=> (factor t v p m-1)/m):=by
    funext m;rw [_root_.slope_def_field,factor_zero];simp
  rwa [eq] at h

theorem radial_first (t v p:ℝ):
    Tendsto (fun m=>(radial t v p m-1)/m) (𝓝[≠]0) (𝓝 (firstRad t)):=by
  have A:Tendsto (fun m:ℝ=>m*((1-t^2)*p^2)) (𝓝 0) (𝓝 0):=by
    have h:ContinuousAt (fun m:ℝ=>m*((1-t^2)*p^2)) 0:=by fun_prop
    simpa using h.tendsto
  have B:ContinuousAt (factor t v p) 0:=(factor_derivative t v p).continuousAt
  have C:=A.add (B.tendsto.const_mul (firstRad t))
  rw [factor_zero,mul_one,zero_add] at C
  apply (C.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,(shapeBlack_near_zero t v).filter_mono nhdsWithin_le_nhds] with m hm hf
  change m*((1-t^2)*p^2)+firstRad t*factor t v p m=(radial t v p m-1)/m
  rw [radial_split hf.ne']
  have nz:m≠0:=hm
  field_simp [nz];ring

theorem radial_second (t v p:ℝ):
    Tendsto (fun m=>(radial t v p m-1-m*firstRad t)/m^2) (𝓝[≠]0) (𝓝 (secondRad t v p)):=by
  have C:=((factor_quotient_limit t v p).const_mul (firstRad t)).const_add ((1-t^2)*p^2)
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin,(shapeBlack_near_zero t v).filter_mono nhdsWithin_le_nhds] with m hm hf
  change (1-t^2)*p^2+firstRad t*((factor t v p m-1)/m)=_
  rw [radial_split hf.ne']
  have nz:m≠0:=hm
  field_simp [nz];ring

theorem radial_cont (t v p:ℝ):ContinuousAt (radial t v p) 0:=by
  unfold radial shapeRadicand shapeBlack
  fun_prop (disch:=norm_num)

theorem radial_zero (t v p:ℝ):radial t v p 0=1:=by
  unfold radial;rw [pure_shape_radicand];simp

theorem sqrt_first (t v p:ℝ):
    Tendsto (fun m=>(sqrt (radial t v p m)-1)/m) (𝓝[≠]0) (𝓝 (firstRad t/2)):=by
  have h:ContinuousAt (fun m:ℝ=>sqrt (radial t v p m)+1) 0:=((continuous_sqrt.continuousAt.comp (radial_cont t v p))).add continuousAt_const
  have H:=h.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have eq:sqrt (radial t v p 0)+1=2:=by rw [radial_zero];norm_num
  rw [eq] at H
  have L:∀ᶠ m:ℝ in 𝓝 0,0<radial t v p m:=(radial_cont t v p).tendsto.eventually (eventually_gt_nhds (by rw [radial_zero];norm_num))
  apply ((radial_first t v p).div H (by norm_num)).congr'
  filter_upwards [self_mem_nhdsWithin,L.filter_mono nhdsWithin_le_nhds] with m hm hr
  have nz:m≠0:=hm
  have sp:sqrt (radial t v p m)+1≠0:=by positivity
  change ((radial t v p m-1)/m)/(sqrt (radial t v p m)+1)=(sqrt (radial t v p m)-1)/m
  field_simp [nz,sp]
  nlinarith [sq_sqrt hr.le]

theorem sqrt_second (t v p:ℝ):
    Tendsto (fun m=>(sqrt (radial t v p m)-1-m*firstRad t/2)/m^2) (𝓝[≠]0)
      (𝓝 ((secondRad t v p-(firstRad t/2)^2)/2)):=by
  have H:=((radial_second t v p).sub ((sqrt_first t v p).pow 2)).div_const 2
  have L:∀ᶠ m:ℝ in 𝓝 0,0<radial t v p m:=(radial_cont t v p).tendsto.eventually (eventually_gt_nhds (by rw [radial_zero];norm_num))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,L.filter_mono nhdsWithin_le_nhds] with m hm hr
  have nz:m≠0:=hm
  field_simp [nz]
  nlinarith [sq_sqrt hr.le]

theorem shape_second_jet {t:ℝ}(ht:t∈Ioo 0 1)(v p:ℝ):
    Tendsto (fun m=>(shapeDensity m t (m*v) (m*p)-1/t^2-m*variation t)/m^2) (𝓝[≠]0)
      (𝓝 (quadratic t v p)):=by
  have H:=(sqrt_second t v p).div_const (t^2)
  have eq:((secondRad t v p-(firstRad t/2)^2)/2)/t^2=quadratic t v p:=by
    unfold secondRad firstRad quadratic kinetic sourceV sourceD constTerm
    field_simp [ht.1.ne'];ring
  rw [eq] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,(shapeBlack_near_zero t v).filter_mono nhdsWithin_le_nhds] with m hm hf
  rw [shape_area ht hf]
  change ((sqrt (radial t v p m)-1-m*firstRad t/2)/m^2)/t^2=_
  unfold radial firstRad variation
  field_simp [ht.1.ne',show m≠0 from hm] <;>ring

#print axioms factor_derivative
#print axioms shape_second_jet
end AdS4CFT3.DiskThermal
