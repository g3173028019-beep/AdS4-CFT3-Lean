import AdS4CFT3.HydroPartnerResolvent
/-! # Exact nonhydrodynamic spectator trace from the static Maxwell mode
The normalized incoming solution on the other master sheet is compared with
the previously verified affine static solution by a true radial Wronskian.
It has nonzero source even at zero frequency, so cannot cancel the shear pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Double
def zz(a u:ℝ):ℂ:=DC.zeroMode a u
def pp(a u:ℝ):ℂ:=(f a u:ℂ)*(-(DC.b a:ℂ))
def wr0{a:ℝ}(ha:a<3)(u:ℝ):=zz a u*flux ha (zeroO a) u-pp a u*fld ha (zeroO a) u
lemma zzn{a u:ℝ}(h:0<a)(ha:a<3)(hu:u≤1):zz a u≠0:=Complex.ofReal_ne_zero.mpr ((DC.hp h.le ha).trans_le (DC.bound h.le hu)).ne'
lemma zzD(a u:ℝ):HasDerivAt (zz a) (-(DC.b a:ℂ)) u:=by
 unfold zz;rw[←Complex.ofReal_neg];exact (DC.zD a u).ofReal_comp
lemma ppD{a:ℝ}(h:0<a)(u:ℝ):HasDerivAt (pp a) (4*(a:ℂ)*(u:ℂ)^2*zz a u) u:=by
 have e:=DC.static h.le u
 have d:(fun t=>f a t*deriv (DC.zeroMode a) t)=fun t=>f a t*(-DC.b a):=funext (fun t=>by rw[(DC.zD a t).deriv])
 rw[d] at e;have g:=e.ofReal_comp;push_cast at g;exact g
lemma wrD0{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):HasDerivAt (wr0 ha) 0 u:=by
 obtain ⟨yd,fp,fd⟩:=charged_shear_equation ha (complementary_unit h ha) hu
 have v:K a (zeroO a).1-mix a (zeroO a).1*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2=4*(a:ℂ)*(u:ℂ)^2:=by unfold zeroO;rw[sameK,othermix];simp[K]
 rw[v] at fd;change HasDerivAt _ (2*(0:ℂ)*_+_*_) u at fd
 apply (((zzD a u).fun_mul fd).fun_sub ((ppD h u).fun_mul yd)).congr_deriv
 rw[←fp];unfold pp;ring
lemma wr_zero{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):wr0 ha u=0:=by
 have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (f':=fun _:ℝ=>(0:ℂ)) (fun v hv=>wrD0 h ha (by rw[uIcc_of_le hu.2] at hv;exact ⟨hu.1.trans hv.1,hv.2⟩)) (intervalIntegrable_const)
 have one:wr0 ha 1=0:=by simp[wr0,pp,(horizon_regular ha (zeroO a)).2.1]
 rw[one,intervalIntegral.integral_zero,zero_sub] at e;simpa using e.symm
lemma static_equal{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):fld ha (zeroO a) u=zz a u/(DC.h a:ℂ):=by
 let g:=fun u:ℝ=>fld ha (zeroO a) u/zz a u
 have dg(v:ℝ)(bv:v∈Ioo u 1):HasDerivAt g 0 v:=by
   have hv:v∈Icc (0:ℝ) 1:=⟨hu.1.trans bv.1.le,bv.2.le⟩
   have e:=wr_zero h ha hv
   unfold wr0 pp at e;rw[←flux_eq ha (complementary_unit h ha) hv] at e
   have nf:(f a v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive ha hv.1 bv.2).ne'
   have ck:DC.lift (P ha (zeroO a)) v*zz a v-fld ha (zeroO a) v* -(DC.b a:ℂ)=0:=by
     apply mul_left_cancel₀ nf;rw[mul_zero];linear_combination (norm:=ring) e
   apply ((fldD ha _ v).fun_div (zzD a v) (zzn h ha bv.2.le)).congr_deriv
   rw[ck,zero_div]
 have c:ContinuousOn g (Icc u 1):=fun v bv=>((fldD ha _ v).continuousAt.div (zzD a v).continuousAt (zzn h ha bv.2)).continuousWithinAt
 have i:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun _:ℝ=>(0:ℂ)) hu.2 c dg intervalIntegrable_const
 rw[intervalIntegral.integral_zero] at i
 have i0:=sub_eq_zero.mp i.symm
 have g1:g 1=1/(DC.h a:ℂ):=by unfold g zz;rw[(horizon_regular ha (zeroO a)).1,DC.tip h.le]
 rw[g1] at i0;change 1/(DC.h a:ℂ)=fld ha (zeroO a) u/zz a u at i0
 field_simp[zzn h ha hu.2,Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne'] at i0 ⊢
 linear_combination (norm:=ring) -i0
theorem spectator{a:ℝ}(h:0<a)(ha:a<3):
 src ha (zeroO a)=1/(DC.h a:ℂ) ∧ Jsrc ha (zeroO a)= -(DC.b a:ℂ)/(DC.h a:ℂ) ∧ src ha (zeroO a)≠0:=by
 have z:=static_equal h ha (u:=0) (by norm_num)
 have fy:=fld_eq ha (zeroO a) (u:=0) (by norm_num)
 have so:src ha (zeroO a)=1/(DC.h a:ℂ):=by change DC.lift (Y ha (zeroO a)) 0=_;rw[fy,z];simp[zz]
 have w:=wr_zero h ha (u:=0) (by norm_num)
 unfold wr0 pp at w;rw[←flux_eq ha (complementary_unit h ha) (u:=0) (by norm_num),←fy] at w
 change zz a 0*((f a 0:ℂ)*derivUV ha (zeroO a))-((f a 0:ℂ)* -(DC.b a:ℂ))*src ha (zeroO a)=0 at w
 simp only[zz,DC.mode0,f0,Complex.ofReal_one,one_mul,so] at w
 refine ⟨so,?_,by rw[so];exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (DC.hp h.le ha).ne')⟩
 unfold Jsrc;change derivUV ha (zeroO a)-(0:ℂ)*_=_;simp only[zero_mul,sub_zero];linear_combination (norm:=ring) w
end AdS4CFT3.Planar.Hydro.Double
