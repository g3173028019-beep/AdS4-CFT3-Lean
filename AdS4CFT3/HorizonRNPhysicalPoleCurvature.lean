import AdS4CFT3.HorizonRNPureNormal
/-! # Quadratic bending of the critical-charge pure-energy pole line
Along the actual holomorphic pole divisor,
(k²−k*²)/(−iω−κ)²→(5/12)(e₀/h₀)²>0. This is not the
bare square root in the KI projector: the coefficient involves the
global normalized radial solution and survives its two-branch cancellation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient
open Mode Angular Skipping
lemma eneg:Exceptional.e0<0:=by
 have i:0≤∫u in (0:ℝ)..1,Core.mode a u:=intervalIntegral.integral_nonneg zero_le_one (fun t _=>(Core.mode_pos a t).le)
 have v:0<Core.mode a 0+2*∫u in (0:ℝ)..1,Core.mode a u:=by linarith[Core.mode_pos a 0]
 have c:0<chi a:=sub_pos.mpr ah
 have e:Exceptional.e0= -(chi a)^2/2*(Core.mode a 0+2*∫u in (0:ℝ)..1,Core.mode a u):=by unfold Exceptional.e0 M0 L0 kr;ring
 rw[e];exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos c)) (by norm_num)) v
lemma tZ0:tailZ 0=(Exceptional.e0:ℂ):=by
 unfold tailZ;rw[centre.1,centre.2,show S 0=κ a by change S (axis 0)=_;rw[Saxis,add_zero],kE];unfold Exceptional.e0;push_cast;rfl
def pcurve(w:ℂ):E:=back (w,0)
lemma p0:pcurve 0=0:=back0
lemma idir:iso.symm (1,0)=(0,1/slopeZ):=by
 apply iso.injective;rw[iso.apply_symm_apply];change (1,0)=jac (0,1/slopeZ);rw[jf];apply Prod.ext <;> dsimp only <;> field_simp[slopeN] <;> ring
lemma pder:HasDerivAt pcurve (0,1/slopeZ) 0:=by
 have bd:HasStrictFDerivAt back (iso.symm:E→L[ℂ]E) 0:=by rw[←map0];exact nonsingular.to_localInverse
 have dw:HasDerivAt (fun w:ℂ=>(w,(0:ℂ))) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
 exact (bd.hasFDerivAt.comp_hasDerivAt (f:=fun w:ℂ=>(w,(0:ℂ))) 0 dw).congr_deriv idir
lemma fdir:fderiv ℂ de 0 ((0,1):E)=(Exceptional.e0:ℂ):=by
 have ax:HasDerivAt axis (0,1) 0:=(hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' _)
 have d:HasDerivAt (fun w=>de (axis w)) (fderiv ℂ de 0 (0,1)) 0:=deA.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=axis) 0 ax
 have q:AnalyticAt ℂ (fun w=>tailZ (axis w)) 0:=by have h:AnalyticAt ℂ tailZ (axis 0):=tailA;exact h.comp (f:=axis) (x:=0) axisA
 have e:HasDerivAt (fun w=>de (axis w)) (Exceptional.e0:ℂ) 0:=by
   rw[show (fun w=>de (axis w))=(fun w=>w*tailZ (axis w)) from funext (fun w=>(axes w).2)]
   apply ((hasDerivAt_id' (0:ℂ)).fun_mul q.differentiableAt.hasDerivAt).congr_deriv;simp[axis0,tZ0]
 exact d.unique e
lemma onpole:∀ᶠw in 𝓝 (0:ℂ),source (pcurve w)=0 ∧ numerator (pcurve w)=w:=by
 have t:ContinuousAt (fun w:ℂ=>(w,(0:ℂ))) 0:=continuous_id.continuousAt.prodMk continuousAt_const
 filter_upwards[t.tendsto.eventually rightInv] with w h using ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
lemma rate{f:ℂ→ℂ}{r:ℂ}(h:HasDerivAt f r 0)(z:f 0=0):Tendsto (fun w:ℂ=>f w/w) (𝓝[≠]0) (𝓝 r):=by
 simpa only[zero_add,z,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h.tendsto_slope_zero
def bend:ℝ:=5/12*(Exceptional.e0/Exceptional.h0)^2
lemma bendP:0<bend:=mul_pos (by norm_num) (sq_pos_of_ne_zero (div_ne_zero eneg.ne central_positive.ne'))
theorem bending:
 Tendsto (fun w:ℂ=>((poles w).1-point.1)/((poles w).2-point.2)^2) (𝓝[≠]0) (𝓝 (bend:ℂ)) ∧ 0<bend:=by
 have bz:HasDerivAt (fun w:ℂ=>(pcurve w).2) (1/slopeZ) 0:=(ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (f:=pcurve) 0 pder
 have bd:HasDerivAt (fun w=>de (pcurve w)) ((1/slopeZ)*(Exceptional.e0:ℂ)) 0:=by
   have d:HasFDerivAt de (fderiv ℂ de 0) (pcurve 0):=by rw[p0];exact deA.differentiableAt.hasFDerivAt
   apply (d.comp_hasDerivAt (f:=pcurve) 0 pder).congr_deriv
   rw[show ((0,1/slopeZ):E)=(1/slopeZ) • ((0,1):E) by apply Prod.ext <;> simp,map_smul,fdir];rfl
 have zs:=rate bz (by rw[p0];rfl)
 have ds:=rate bd (by rw[p0,de0])
 have pT:=pder.continuousAt.tendsto;rw[p0] at pT
 have os:=doA.continuousAt.tendsto.comp (pT.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℂ))))
 rw[dO0] at os
 have h0:(Exceptional.h0:ℂ)≠0:=Complex.ofReal_ne_zero.mpr central_positive.ne'
 have nz : (1:ℂ)/slopeZ≠0:=div_ne_zero one_ne_zero slopeN
 have q:=(((ds.div os h0).div zs nz).pow 2).const_mul (5/12:ℂ)
 have br:(5/12:ℂ)*(((1/slopeZ)*(Exceptional.e0:ℂ))/(Exceptional.h0:ℂ)/(1/slopeZ))^2=(bend:ℂ):=by unfold bend;push_cast;field_simp[h0,slopeN] <;> ring
 rw[br] at q
 refine ⟨q.congr' ?_,bendP⟩
 filter_upwards[onpole.filter_mono nhdsWithin_le_nhds,os.eventually_ne h0,zs.eventually_ne nz,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with w eq on zn wn
 have n:w≠0:=wn
 have z:(pcurve w).2≠0:=fun e=>zn (by rw[e,zero_div])
 have y:(pcurve w).1=(de (pcurve w)/do_ (pcurve w))^2:=by
   have f:=eq.1;unfold source at f
   rw[div_pow];apply (eq_div_iff (pow_ne_zero 2 on)).mpr;exact (sub_eq_zero.mp f).symm
 change (5/12:ℂ)*(de (pcurve w)/w/do_ (pcurve w)/((pcurve w).2/w))^2=(K (pcurve w)-(-c))/(S (pcurve w)-κ a)^2
 unfold K S c;rw[←kE,y];field_simp[n,z,on];ring
end AdS4CFT3.Planar.Hor.RN.Exceptional.Quotient

