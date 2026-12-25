import AdS4CFT3.HydroQuarticMonotone
/-! # A unique finite-charge reversal in the first subleading shear dispersion
The quartic relaxation correction is negative at small charge, crosses zero
exactly once, then diverges positively toward extremality. This concerns
the correction, not an instability of the long-wavelength diffusion pole. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation.Extremal
lemma pform(a u:ℝ):num a u=((a*u-1)*u^2*(1+u+a*u*(1-u)))/(c a)^2:=by unfold num;ring
lemma negline{a:ℝ}(ap:0<a):line a<0:=by unfold line t c;exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by positivity))) (by positivity)
lemma g2{a u:ℝ}(a2:a≤2)(hu:u∈Icc (0:ℝ) 1):1≤normF a u:=by
 have t:u*(1-u)*(1+2*u)≥0:=mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (by linarith[hu.1])
 have k:0≤(2-a)*u^3:=mul_nonneg (sub_nonneg.mpr a2) (pow_nonneg hu.1 _)
 unfold normF;nlinarith
theorem negative_low{a:ℝ}(ap:0<a)(a2:a≤2):q4 a<0:=by
 have a1:a<3:=by linarith
 have cp:0<c a:=by unfold c;positivity
 have fC:IntervalIntegrable (fun u=>num a u/normF a u) volume 0 1:=(cont ap a1).intervalIntegrable_of_Icc zero_le_one
 by_cases al:a≤1
 · have non':(∫u in (0:ℝ)..1,num a u/normF a u)≤∫_ in (0:ℝ)..1,(0:ℝ):=by
     apply intervalIntegral.integral_mono_on zero_le_one fC (continuous_const.intervalIntegrable ..)
     intro u hu;rw[pform];apply div_nonpos_of_nonpos_of_nonneg _ (g2 a2 hu |>.trans' (by norm_num:0≤(1:ℝ)))
     apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
     have x:a*u≤1:=by simpa using mul_le_mul al hu.2 hu.1 (by norm_num:0≤(1:ℝ))
     have w:0≤1+u+a*u*(1-u):=by nlinarith[mul_nonneg (mul_nonneg ap.le hu.1) (sub_nonneg.mpr hu.2),hu.1]
     exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr x) (sq_nonneg _)) w
   have non:(∫u in (0:ℝ)..1,num a u/normF a u)≤0:=by simpa using non'
   change line a+_<0;linarith[negline ap]
 · have h1:1≤a:=le_of_not_ge al
   let C0:=3*(a-1)/(c a)^2
   have ck:0≤C0:=div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (sq_nonneg _)
   have bound(u:ℝ)(hu:u∈Icc (0:ℝ) 1):num a u/normF a u≤C0*u^2:=by
     have ww:0≤1+u+a*u*(1-u):=by nlinarith[mul_nonneg (mul_nonneg ap.le hu.1) (sub_nonneg.mpr hu.2),hu.1]
     have wu:1+u+a*u*(1-u)≤3:=by
       have m:=mul_le_mul_of_nonneg_right a2 (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
       nlinarith[sq_nonneg (u-3/4),hu.1,hu.2]
     have ax:a*u-1≤a-1:=by nlinarith[mul_nonneg ap.le (sub_nonneg.mpr hu.2)]
     have bx:((a*u-1)*u^2)*(1+u+a*u*(1-u))≤((a-1)*u^2)*3:=mul_le_mul (mul_le_mul_of_nonneg_right ax (sq_nonneg _)) wu ww (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))
     have n:num a u≤C0*u^2:=by
       rw[pform];unfold C0;rw[div_mul_eq_mul_div];apply div_le_div_of_nonneg_right _ (sq_nonneg _);nlinarith
     have g:=g2 a2 hu;apply (div_le_iff₀ (by linarith:0<normF a u)).mpr
     exact n.trans (by nlinarith[mul_nonneg (mul_nonneg ck (sq_nonneg u)) (sub_nonneg.mpr g)])
   have iv:=intervalIntegral.integral_mono_on zero_le_one fC ((show Continuous (fun u:ℝ=>C0*u^2) by fun_prop).intervalIntegrable ..) bound
   rw[intervalIntegral.integral_const_mul,integral_pow] at iv;norm_num at iv
   have cneg:line a+C0*(1/3)<0:=by
     unfold line C0 t c
     have c:0<(1+a)^3:=by positivity
     have form: -(4*a/(3*(1+a)))^2/(4*(3*(1+a)))+3*(a-1)/(3*(1+a))^2*(1/3)= -(a^2+3)/(27*(1+a)^3):=by field_simp[show 1+a≠0 by positivity] <;> ring
     rw[form];exact div_neg_of_neg_of_pos (by linarith[sq_nonneg a]) (by positivity)
   change line a+_<0;linarith
lemma q4continuous{b:ℝ}(b0:2≤b)(b1:b<3):ContinuousOn q4 (Icc 2 b):=by
 let B:=Icc (2:ℝ) b
 let F:=fun p:B×ℝ=>num p.1 (DC.clip p.2)/normF p.1 (DC.clip p.2)
 have ca:Continuous (fun p:B×ℝ=>(p.1:ℝ)):=continuous_subtype_val.comp continuous_fst
 have cu:Continuous (fun p:B×ℝ=>(DC.clip p.2:ℝ)):=continuous_subtype_val.comp (DC.clipC.comp continuous_snd)
 have cn:Continuous (fun p:B×ℝ=>num p.1 (DC.clip p.2)):=by
   have ax:Continuous (fun p:B×ℝ=>1+(p.1:ℝ)):=continuous_const.add ca
   have nc:Continuous (fun p:B×ℝ=>((p.1:ℝ)*(DC.clip p.2:ℝ)-1)*((DC.clip p.2:ℝ)^2+(1+(p.1:ℝ))*(DC.clip p.2:ℝ)^3-(p.1:ℝ)*(DC.clip p.2:ℝ)^4)):=
     ((ca.mul cu).sub continuous_const).mul (((cu.pow 2).add (ax.mul (cu.pow 3))).sub (ca.mul (cu.pow 4)))
   have cd:Continuous (fun p:B×ℝ=>(3*(1+(p.1:ℝ)))^2):=(continuous_const.mul ax).pow 2
   apply nc.div cd
   intro p;apply pow_ne_zero;have g:2≤(p.1:ℝ):=p.1.property.1;positivity
 have cg:Continuous (fun p:B×ℝ=>normF p.1 (DC.clip p.2)):=by unfold normF;fun_prop
 have fc:Continuous F:=cn.div cg (fun p=>(Hor.RN.Core.gpos (p.1.property.2.trans_lt b1) (DC.clip p.2).property).ne')
 have i:Continuous (fun p:B=>∫u in (0:ℝ)..1,num p (DC.clip u)/normF p (DC.clip u)):=
   intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=fun p:B=>fun u:ℝ=>num p (DC.clip u)/normF p (DC.clip u)) fc 0 1
 have cc:Continuous (fun p:B=>line (p:ℝ)):=(continuousOn_iff_continuous_restrict.mp (fun (a:ℝ)(ha:a∈B)=>(lineD (by linarith[ha.1])).continuousAt.continuousWithinAt))
 apply continuousOn_iff_continuous_restrict.mpr
 apply (cc.add i).congr;intro p;change line p+(∫u in (0:ℝ)..1,num p (DC.clip u)/normF p (DC.clip u))=line p+(∫u in (0:ℝ)..1,num p u/normF p u);apply congrArg (fun v:ℝ=>line p+v)
 apply intervalIntegral.integral_congr;intro u hu;rw[uIcc_of_le zero_le_one] at hu;dsimp only;rw[DC.clip_val hu]
theorem unique_reversal:∃!a:ℝ,0<a ∧ a<3 ∧ q4 a=0:=by
 have ex:(∀ᶠb in 𝓝[<](3:ℝ),2≤b ∧ b<3 ∧ 0<q4 b):=by
   filter_upwards[eventually_charge,divergence.eventually_gt_atTop 0] with b x y using ⟨x.1,x.2,y⟩
 obtain ⟨b,bb,bc,bv⟩:=ex.exists
 have n:=negative_low (a:=(2:ℝ)) (by norm_num) le_rfl
 obtain ⟨x,hx,xe⟩:=intermediate_value_Icc bb (q4continuous bb bc) (show (0:ℝ)∈Icc (q4 2) (q4 b) from ⟨n.le,bv.le⟩)
 have xp:0<x:=by linarith[hx.1]
 have xl:x<3:=hx.2.trans_lt bc
 refine ⟨x,⟨xp,xl,xe⟩,?_⟩;intro y ⟨yp,yl,ye⟩
 have yh:2≤y:=by by_contra! b;have nn:=negative_low yp b.le;linarith
 exact strict_quartic.injOn ⟨yh,yl⟩ ⟨hx.1,xl⟩ (ye.trans xe.symm)
end AdS4CFT3.Planar.Hydro.Variation.Extremal
