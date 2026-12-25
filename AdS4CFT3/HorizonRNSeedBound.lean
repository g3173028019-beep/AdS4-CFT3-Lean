import AdS4CFT3.HorizonRNEnergySignal
/-! # Strict seed comparison removes a possible companion-path cancellation
At α=3/5, [(1+u)h−g]=2(1−u)(1+3u)/5 is positive in the
interior. Hence Φ*(u)<(1+u)/2 and the central fixed-frequency scaled
Robin coefficient is strictly positive. No numerical quadrature is needed. -/
noncomputable section
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hor.RN.Exceptional
open Mode Angular Skipping
def rel(u:ℝ):=Core.mode a u/(1+u)
lemma compare_poly(u:ℝ):Core.h a u*(1+u)-normF a u=2/5*(1-u)*(1+3*u):=by unfold Core.h normF a;ring
lemma increasing:StrictMonoOn rel (Icc (0:ℝ) 1):=by
 have d(u:ℝ)(hu:u∈Icc (0:ℝ) 1):HasDerivAt rel (Core.mode a u*(Core.beta a u*(1+u)-1)/(1+u)^2) u:=by
   have den:0<1+u:=by linarith [hu.1]
   apply ((Core.modeD ah hu).fun_div ((hasDerivAt_id' u).const_add 1) den.ne').congr_deriv;ring
 apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun u hu=>(d u hu).continuousAt.continuousWithinAt)
 intro u hu;rw[interior_Icc] at hu
 have q:=compare_poly u
 have g:=Core.gpos ah ⟨hu.1.le,hu.2.le⟩;have den:0<1+u:=by linarith[hu.1]
 have e:1<Core.beta a u*(1+u):=by
   unfold Core.beta;rw[div_mul_eq_mul_div,lt_div_iff₀ g,one_mul]
   have v:=mul_pos (mul_pos (by norm_num:0<(2/5:ℝ)) (sub_pos.mpr hu.2)) (show 0<1+3*u by linarith[hu.1])
   linarith
 rw[(d u ⟨hu.1.le,hu.2.le⟩).deriv];exact div_pos (mul_pos (Core.mode_pos a u) (sub_pos.mpr e)) (sq_pos_of_pos den)
theorem upper_seed{u:ℝ}(hu:u∈Ico (0:ℝ) 1):Core.mode a u<(1+u)/2:=by
 have e:=increasing (a:=u) (b:=1) ⟨hu.1,hu.2.le⟩ (by norm_num) hu.2
 unfold rel at e;rw[Core.mode1] at e;have d:0<1+u:=by linarith[hu.1]
 have z:Core.mode a u<(1/(1+1))*(1+u):=(div_lt_iff₀ d).mp e;linarith
theorem central_positive:0<h0:=by
 have ub:(∫u in (0:ℝ)..1,Core.mode a u)≤3/4:=by
   have le(u:ℝ)(hu:u∈Icc (0:ℝ) 1):Core.mode a u≤(1+u)/2:=by
     rcases hu.2.eq_or_lt with hu1|lt
     · rw[hu1,Core.mode1];norm_num
     · exact (upper_seed ⟨hu.1,lt⟩).le
   have h:=intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one (f:=Core.mode a) (g:=fun u:ℝ=>(1+u)/2)
     ((Core.modeC ah).intervalIntegrable ..) ((show Continuous (fun u:ℝ=>(1+u)/2) by fun_prop).intervalIntegrable ..)
     le
   have p(u:ℝ):HasDerivAt (fun t:ℝ=>t/2+t^2/4) ((1+u)/2) u:=by
     apply (((hasDerivAt_id' u).div_const 2).fun_add ((hasDerivAt_pow 2 u).div_const 4)).congr_deriv;ring
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>p t) ((show Continuous (fun u:ℝ=>(1+u)/2) by fun_prop).intervalIntegrable ..)] at h;norm_num at h ⊢;exact h
 have o:=upper_seed (u:=0) (by norm_num)
 unfold h0 e0 M0 L0 kr chi a at *;norm_num at *;linarith
end AdS4CFT3.Planar.Hor.RN.Exceptional
