import AdS4CFT3.HydroVariation
/-! # Closed radial slope for the first true momentum correction
The global normalized mode variation has no free integration constant.
Only elementary one-dimensional quadrature over the blackening cubic remains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation
open Hor.RN.Mode (U)
lemma liftU{u:ℝ}(h:u∈Icc (0:ℝ) 1):DC.lift U u=(u:ℂ):=by change ((DC.clip u:ℝ):ℂ)=_;rw[DC.clip_val h]
lemma tt0{a:ℝ}(h:0<a)(ha:a<3):tt h ha 0=0:=by unfold tt;rw[curve0];rfl
theorem local_slope{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Icc (0:ℝ) 1):
 (f a u:ℂ)*((u:ℂ)*DC.lift (P1 h ha) u-DC.lift (Y1 h ha) u)=
 -(diff a:ℂ)*(u:ℂ)^2+(u:ℂ)^3/3-t1 a*(u:ℂ)^4/4:=by
 have yd:=yD h ha u;have pd:=pD h ha u;have rd:=exact_diffusion h ha;have td:=inverseslope h ha
 have lhs:=((pd.const_mul ((u:ℂ)*(f a u:ℂ))).fun_sub (yd.const_mul (f a u:ℂ))).fun_sub (((rd.const_mul 2).mul_const (u:ℂ)).fun_mul yd)
 have d0:=(rd.const_mul (-2)).fun_mul (cmA h ha u 0).differentiableAt.hasDerivAt
 have d1:=(hasDerivAt_id' (0:ℂ)).fun_mul (cmA h ha u 1).differentiableAt.hasDerivAt
 have d2:=td.fun_mul (cmA h ha u 2).differentiableAt.hasDerivAt
 have rhs:=(d0.fun_add d1).fun_sub d2
 have ex:=lhs.unique (rhs.congr_of_eventuallyEq (finite_radius h ha hu))
 simp only[r0,tt0,yb0,liftU hu,cm0 h ha hu,zero_mul,mul_zero,add_zero,zero_add,one_mul] at ex
 norm_num at ex
 linear_combination (norm:=ring) ex
def denc(a u:ℝ):=(a*u-1)/(3*(1+a)*normF a u)
lemma t1E{a:ℝ}(h:0<a):t1 a=4*(a:ℂ)/c0 a:=by
 unfold t1 k0;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
lemma dE(a:ℝ):(diff a:ℂ)=1/c0 a:=by unfold diff c0;push_cast;rfl
def rr{a:ℝ}(h:0<a)(ha:a<3)(u:ℝ):= -prim (P1 h ha) u/(u:ℂ)
lemma rD{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Ioo (0:ℝ) 1):HasDerivAt (rr h ha) (denc a u:ℂ) u:=by
 have u0:((u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.1.ne'
 have f0:((f a u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive ha hu.1.le hu.2).ne'
 have g0:(normF a u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Hor.RN.Core.gpos ha ⟨hu.1.le,hu.2.le⟩).ne'
 have au:1+(a:ℂ)≠0:=by exact_mod_cast (show 1+a≠0 by positivity)
 have u1:(1:ℂ)-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu.2).ne'
 have idc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
 apply ((primD (P1 h ha) u).fun_neg.fun_div idc u0).congr_deriv
 rw[←fy h ha ⟨hu.1.le,hu.2.le⟩]
 calc _=((f a u:ℂ)*((u:ℂ)*DC.lift (P1 h ha) u-DC.lift (Y1 h ha) u))/((f a u:ℂ)*(u:ℂ)^2):=by field_simp[f0,u0] <;> ring
      _=_:=by rw[local_slope h ha ⟨hu.1.le,hu.2.le⟩,t1E h,dE,fac];unfold denc c0;push_cast;field_simp[g0,au,u1,u0] <;> ring
lemma dCont{a:ℝ}(h:0<a)(ha:a<3):ContinuousOn (denc a) (Icc 0 1):=by
 exact ContinuousOn.div (show ContinuousOn (fun u:ℝ=>a*u-1) _ from (continuous_const.mul continuous_id |>.sub continuous_const).continuousOn)
   (show ContinuousOn (fun u:ℝ=>3*(1+a)*normF a u) _ by unfold normF;fun_prop)
   (fun u hu=>mul_ne_zero (show 3*(1+a)≠0 by positivity) (Hor.RN.Core.gpos ha hu).ne')
def tailDens(a u:ℝ):=∫v in u..1,denc a v
theorem explicit_variation{a u:ℝ}(h:0<a)(ha:a<3)(hu:u∈Ioc (0:ℝ) 1):
 DC.lift (Y1 h ha) u= -(u:ℂ)*(tailDens a u:ℂ):=by
 have dc:ContinuousOn (denc a) (Icc u 1):=(dCont h ha).mono (Icc_subset_Icc_left hu.1.le)
 have cont:ContinuousOn (rr h ha) (Icc u 1):=by
   apply ContinuousOn.div
   · exact continuousOn_of_forall_continuousAt (fun v _=>(primD (P1 h ha) v).fun_neg.continuousAt)
   · exact Complex.continuous_ofReal.continuousOn
   · intro v hv;exact Complex.ofReal_ne_zero.mpr (hu.1.trans_le hv.1).ne'
 have fin:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2 cont (fun v hv=>rD h ha ⟨hu.1.trans hv.1,hv.2⟩)
   ((Complex.continuous_ofReal.comp_continuousOn dc).intervalIntegrable_of_Icc hu.2)
 rw[intervalIntegral.integral_ofReal] at fin
 change (tailDens a u:ℂ)=rr h ha 1-rr h ha u at fin
 have one:rr h ha 1=0:=by simp[rr,prim]
 rw[one] at fin
 have us:rr h ha u=DC.lift (Y1 h ha) u/(u:ℂ):=by unfold rr;rw[←fy h ha ⟨hu.1.le,hu.2⟩]
 rw[us,zero_sub] at fin;have un:((u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr hu.1.ne'
 field_simp[un] at fin;linear_combination (norm:=ring) fin
end AdS4CFT3.Planar.Hydro.Variation
