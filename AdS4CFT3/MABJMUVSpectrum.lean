import AdS4CFT3.MABJMIRExponents
/-! UV mass data from the actual real-slice potential, not an assumed
ABJM scaling dimension. In 8πG=1 and UV AdS-radius units, canonical
fields √6 t and √2 y (X=y²) both have mass²=-2. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem potential_t_axis {t:ℝ}(ht:|t|<1):
    potential t 0= -6*(1+t^2)/(1-t^2):=by
  have h:=abs_lt.mp ht
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  unfold potential F W K
  simp
  have eq:((sqrt (1-t^2))^3)^2=(1-t^2)^3:=by
    rw [show ((sqrt (1-t^2))^3)^2=((sqrt (1-t^2))^2)^3 by ring,sq_sqrt p.le]
  simp only [mul_pow,inv_pow,eq]
  field_simp [p.ne'];ring

theorem potential_X_axis {X:ℝ}(hx:X≠1):
    potential 0 X=(8*X-6)/(1-X)^2:=by
  unfold potential F W H K
  norm_num
  field_simp [sub_ne_zero.mpr hx.symm];ring

theorem t_axis_quadratic :
    Tendsto (fun t=>(potential t 0+6)/t^2) (𝓝[≠]0) (𝓝 (-12)):=by
  have C:ContinuousAt (fun t:ℝ=> -12/(1-t^2)) 0:=by fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  norm_num at T
  apply T.congr'
  have h:∀ᶠ t:ℝ in 𝓝 0,|t|<1:=by filter_upwards [Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with t ht;exact abs_lt.mpr ht
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h
  have p:0<1-t^2:=by
    have h:=abs_lt.mp h
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  change -12/(1-t^2)=(potential t 0+6)/t^2
  rw [potential_t_axis h]
  field_simp [p.ne',show t≠0 from ht] <;>ring

theorem y_axis_quadratic :
    Tendsto (fun y=>(potential 0 (y^2)+6)/y^2) (𝓝[≠]0) (𝓝 (-4)):=by
  have C:ContinuousAt (fun t:ℝ=>(6*t^2-4)/(1-t^2)^2) 0:=by fun_prop (disch:=norm_num)
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  norm_num at T
  apply T.congr'
  have h:∀ᶠ t:ℝ in 𝓝 0,|t|<1:=by filter_upwards [Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with t ht;exact abs_lt.mpr ht
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with y hy h
  have p:0<1-y^2:=by
    have h:=abs_lt.mp h
    nlinarith [mul_pos (show 0<1+y by linarith [h.1]) (show 0<1-y by linarith [h.2])]
  change (6*y^2-4)/(1-y^2)^2=(potential 0 (y^2)+6)/y^2
  rw [potential_X_axis (sub_pos.mp p).ne]
  field_simp [p.ne',show y≠0 from hy] <;>ring

theorem UV_canonical_mass_t :
    Tendsto (fun t=>(potential t 0/2+3)/(6*t^2)) (𝓝[≠]0) (𝓝 (-1)):=by
  have H:=t_axis_quadratic.div_const (12:ℝ)
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  ring

theorem UV_canonical_mass_y :
    Tendsto (fun y=>(potential 0 (y^2)/2+3)/(2*y^2)) (𝓝[≠]0) (𝓝 (-1)):=by
  have H:=y_axis_quadratic.div_const (4:ℝ)
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  ring

theorem UV_dimensions (d:ℝ):d*(d-3)= -2 ↔ d=1 ∨ d=2:=by
  rw [←sub_eq_zero]
  have h:d*(d-3)-(-2)=(d-1)*(d-2):=by ring
  rw [h,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem IR_potential_X_stationary:HasDerivAt (potential warner) 0 (1/3):=by
  have A:=F_X_IR_derivative.pow 2
  rw [superpotential_zero_factors.1] at A
  norm_num at A
  have C:=IR_W_stationary.2.pow 2
  rw [mul_zero] at C
  have eq:potential warner=fun X=>(3*F warner X^2-3*W warner X^2)/2:=by
    funext X;unfold potential;rw [superpotential_zero_factors.2];ring
  rw [eq]
  convert ((A.const_mul 3).fun_sub (C.const_mul 3)).div_const 2 using 1 <;>norm_num

#print axioms UV_canonical_mass_t
#print axioms UV_canonical_mass_y
#print axioms IR_potential_X_stationary
end AdS4CFT3.MABJM
