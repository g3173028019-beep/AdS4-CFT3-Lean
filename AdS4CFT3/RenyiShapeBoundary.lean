import AdS4CFT3.RenyiShapeSumRule
/-! # The UV normalizable coefficient follows from the normalized field equation
The existence of β and of its defining order-three limit is derived from
two endpoint values. No differentiation of an asymptotic remainder is used. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Filter Real Set
open scoped Topology
def yd(M Q:ℝ)(y:ℝ→ℝ)(u:ℝ):= -u*((1+M*u)*Y y u+u*defect M Q y (1/u))/F M Q u
def remainder(y:ℝ→ℝ)(u:ℝ):=Y y u-1+u^2/2
lemma interiorUV {H:ℝ}(hH:0<H):∀ᶠ u:ℝ in 𝓝[>] 0,0<u ∧ u<1/H:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_div_pos.mpr hH))] with u p h using ⟨p,h⟩
lemma YD {H M Q u:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(hu:0<u)(hb:u<1/H):
    HasDerivAt (Y y) (yd M Q y u) u:=by
  have r:=reciprocal e.positive hu hb
  have du:HasDerivAt (fun t:ℝ=>1/t) (-1/u^2) u:=by apply ((hasDerivAt_const u (1:ℝ)).fun_div (hasDerivAt_id' u) hu.ne').congr_deriv;ring
  apply (((m.d _ r).hasDerivAt.comp u du).congr_of_eventuallyEq ?_).congr_deriv
  · unfold yd defect flux;rw [Yp y hu,F_eq hu.ne'];field_simp [hu.ne',(e.outside _ r).ne',show f M Q u⁻¹≠0 by simpa only [one_div] using (e.outside _ r).ne'] <;> ring
  · filter_upwards [Ioi_mem_nhds hu] with t ht using Yp y ht
lemma inv0:Tendsto (fun t:ℝ=>1/t) (𝓝[>] 0) atTop:=by simpa [one_div] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
lemma coord0:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
lemma FU(M Q:ℝ):Tendsto (F M Q) (𝓝[>] 0) (𝓝 1):=by
  have c:Continuous (F M Q):=by unfold F;fun_prop
  simpa only [F,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),mul_zero,sub_zero] using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
lemma boundary_u {H M Q d:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)
    (lim:Tendsto (defect M Q y) atTop (𝓝 d)):
    Tendsto (fun u=>remainder y u/u^3) (𝓝[>] 0) (𝓝 (-(M+d)/3)):=by
  have hs:=interiorUV e.positive
  have Yz:Tendsto (Y y) (𝓝[>] 0) (𝓝 1):=by simpa only [Y0] using (Y0C m).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have Dz:Tendsto (fun u:ℝ=>defect M Q y (1/u)) (𝓝[>] 0) (𝓝 d):=lim.comp inv0
  have Uz:=coord0;have Fz:=FU M Q
  have S:=(((Uz.const_mul M).const_add 1).mul Yz).add (Uz.mul Dz)
  have Ydz:Tendsto (yd M Q y) (𝓝[>] 0) (𝓝 0):=by
    have h:=(Uz.neg.mul S).div Fz one_ne_zero
    change Tendsto (fun u:ℝ=> -u*((1+M*u)*Y y u+u*defect M Q y (1/u))/F M Q u) _ _
    simpa only [yd,Pi.div_def,neg_zero,mul_zero,add_zero,mul_one,zero_mul,zero_div] using h
  have z:Tendsto (fun u:ℝ=>Y y u-1) (𝓝[>] 0) (𝓝 0):=by simpa only [sub_self] using Yz.sub_const 1
  have d₁:∀ᶠ u in 𝓝[>] 0,HasDerivAt (fun t=>Y y t-1) (yd M Q y u) u:=hs.mono (fun _ h=>(YD e m h.1 h.2).sub_const 1)
  have d₂:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun t:ℝ=>t) 1 u:=Eventually.of_forall hasDerivAt_id'
  have first:Tendsto (fun u:ℝ=>(Y y u-1)/u) (𝓝[>] 0) (𝓝 0):=
    HasDerivAt.lhopital_zero_nhdsGT d₁ d₂ (Eventually.of_forall (fun _=>one_ne_zero)) z Uz (by simpa only [div_one] using Ydz)
  have a0:Tendsto (fun u:ℝ=> -u-2*M*u^2-Q^2*u^3) (𝓝[>] 0) (𝓝 0):=by
    have c:Continuous (fun u:ℝ=> -u-2*M*u^2-Q^2*u^3):=by fun_prop
    simpa using (c.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have h:=((((a0.sub first).sub (Yz.const_mul M)).sub Dz).div Fz one_ne_zero).div_const 3
  have derivative:Tendsto (fun u=>(yd M Q y u+u)/(3*u^2)) (𝓝[>] 0) (𝓝 (-(M+d)/3)):=by
    simp only [sub_self,zero_sub,mul_one,div_one] at h
    rw [show -(M+d)= -M-d by ring]
    apply h.congr';filter_upwards [hs] with t ht
    change ((-t-2*M*t^2-Q^2*t^3-(Y y t-1)/t-M*Y y t-defect M Q y (1/t))/F M Q t)/3=(yd M Q y t+t)/(3*t^2)
    rw [show -t-2*M*t^2-Q^2*t^3=(F M Q t-1)/t by unfold F;field_simp [ht.1.ne'];ring]
    unfold yd;field_simp [ht.1.ne',(Fpos e ht.1.le ht.2).ne'];ring
  have df:∀ᶠ u in 𝓝[>] 0,HasDerivAt (remainder y) (yd M Q y u+u) u:=by
    filter_upwards [hs] with t ht
    apply (((YD e m ht.1 ht.2).sub_const 1).fun_add (((hasDerivAt_id' t).fun_pow 2).div_const 2)).congr_deriv;ring
  have dg:∀ᶠ u:ℝ in 𝓝[>] 0,HasDerivAt (fun t:ℝ=>t^3) (3*u^2) u:=Eventually.of_forall (fun t=>by apply ((hasDerivAt_id' t).fun_pow 3).congr_deriv;ring)
  have nz:=hs.mono (fun _ h=>mul_ne_zero (by norm_num:(3:ℝ)≠0) (pow_ne_zero 2 h.1.ne'))
  have F0:Tendsto (remainder y) (𝓝[>] 0) (𝓝 0):=by
    change Tendsto (fun u:ℝ=>Y y u-1+u^2/2) _ _
    have l:=z.add ((Uz.pow 2).div_const 2);simpa only [remainder,zero_pow (by decide:2≠0),zero_div,add_zero] using l
  have G0:Tendsto (fun t:ℝ=>t^3) (𝓝[>] 0) (𝓝 0):=by simpa using Uz.pow 3
  exact HasDerivAt.lhopital_zero_nhdsGT df dg nz F0 G0 derivative
theorem beta {H M Q d:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)
    (lim:Tendsto (defect M Q y) atTop (𝓝 d)):UVcoefficient y (-(M+d)/3):=by
  have i:Tendsto (fun r:ℝ=>1/r) atTop (𝓝[>] 0):=by simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))
  apply ((boundary_u e m lim).comp i).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  dsimp only [Function.comp_apply,remainder];rw [Yp y (one_div_pos.mpr hr),one_div_one_div];field_simp [hr.ne'] <;> ring
theorem strict_beta {H M Q:ℝ}{y:ℝ→ℝ}(e:Exterior H M Q)(m:Dirichlet H M Q y)(ord:Q^2<M^2):
    ∃β:ℝ,UVcoefficient y β ∧ -M/3<β:=by
  obtain ⟨d,_,lz,ld⟩:=sum_rule e m
  exact ⟨_,beta e m ld,by linarith [strict_uv e m ord lz]⟩
end AdS4CFT3.Renyi.Shape.General
