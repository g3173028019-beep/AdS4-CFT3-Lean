import AdS4CFT3.HydroQuarticExtremal
/-! # Strict monotonicity of the true charged shear quartic coefficient for Q²≥2 -/
noncomputable section
set_option maxHeartbeats 720000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation.Extremal
def pnum(a u:ℝ):=(a*u-1)*(u^2+(1+a)*u^3-a*u^4)
def rhs(a u:ℝ):=(2*u^2*(normF a u)^2+(1+a)*pnum a u*u^3)/(9*(1+a)^3*(normF a u)^2)
def line(a:ℝ):= -(t a)^2/(4*c a)
lemma kernelD{a u:ℝ}(aa:0<a)(al:a<3)(hu:u∈Icc (0:ℝ) 1):HasDerivAt (fun b=>num b u/normF b u) (rhs a u) a:=by
 have x:=hasDerivAt_id' a
 have a1:=((hasDerivAt_const a (1:ℝ)).fun_add x)
 have P:=((x.mul_const u).fun_sub (hasDerivAt_const a (1:ℝ))).fun_mul (((hasDerivAt_const a (u^2)).fun_add (a1.mul_const (u^3))).fun_sub (x.mul_const (u^4)))
 have g:=((hasDerivAt_const a (1+u+u^2)).fun_sub (x.mul_const (u^3)))
 have c2:((3*(1+a))^2:ℝ)≠0:=by positivity
 apply ((P.fun_div ((a1.const_mul 3).fun_pow 2) c2).fun_div g (Hor.RN.Core.gpos al hu).ne').congr_deriv
 unfold rhs pnum normF;field_simp[show 1+a≠0 by positivity,show 1+u+u^2-a*u^3≠0 from (Hor.RN.Core.gpos al hu).ne'] <;> ring
lemma ga{a u:ℝ}(b:a*u≤1)(hu:u∈Icc (0:ℝ) 1):1+u≤normF a u:=by
 unfold normF;nlinarith[mul_nonneg (sub_nonneg.mpr b) (sq_nonneg u)]
lemma pminus{a u:ℝ}(aa:0≤a)(b:a*u≤1)(hu:u∈Icc (0:ℝ) 1): -2*u^2≤pnum a u:=by
 have mul0:0≤a*u:=mul_nonneg aa hu.1
 have ww:0≤1+u+a*u*(1-u):=by nlinarith[mul_nonneg mul0 (sub_nonneg.mpr hu.2),hu.1]
 have wt:1+u+a*u*(1-u)≤2:=by nlinarith[mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hu.2)]
 have L:-(1+u+a*u*(1-u))≤(a*u-1)*(1+u+a*u*(1-u)):=by nlinarith[mul_nonneg mul0 ww]
 have eq:pnum a u=((a*u-1)*(1+u+a*u*(1-u)))*u^2:=by unfold pnum;ring
 rw[eq];exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
lemma kernel_pos{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):0≤rhs a u:=by
 have ap:0≤a:=by linarith
 have NN:0≤u:=hu.1;have gp:=Hor.RN.Core.gpos a1 hu
 unfold rhs;apply div_nonneg _ (by positivity)
 by_cases au:1≤a*u
 · have w:0≤1+u+a*u*(1-u):=by nlinarith[mul_nonneg (mul_nonneg ap NN) (sub_nonneg.mpr hu.2)]
   have p:0≤pnum a u:=by rw[show pnum a u=(a*u-1)*u^2*(1+u+a*u*(1-u)) by unfold pnum;ring];exact mul_nonneg (mul_nonneg (sub_nonneg.mpr au) (sq_nonneg _)) w
   positivity
 · have au':a*u≤1:=le_of_not_ge au
   have half:u≤1/2:=by nlinarith[mul_nonneg (sub_nonneg.mpr a0) NN]
   have cube:u^3≤(1/2:ℝ)^3:=by gcongr
   have C:(1+a)*u^3≤1/2:=by
     have m:=mul_le_mul (show 1+a≤4 by linarith) cube (pow_nonneg NN 3) (by norm_num:0≤(4:ℝ));norm_num at m;exact m
   have cp:0≤(1+a)*u^3:=by positivity
   have p:=pminus ap au' hu
   have e: -u^2≤(1+a)*pnum a u*u^3:=by
     have d:=mul_le_mul_of_nonneg_left p cp
     nlinarith[mul_nonneg (sub_nonneg.mpr C) (sq_nonneg u)]
   have g1:=ga au' hu
   have g2:1≤(normF a u)^2:=by nlinarith[mul_nonneg (show 0≤normF a u-1 by linarith) (show 0≤normF a u+1 by linarith)]
   nlinarith[mul_nonneg (sq_nonneg u) (sub_nonneg.mpr g2),sq_nonneg u]
lemma mono_kernel{u:ℝ}(hu:u∈Icc (0:ℝ) 1):MonotoneOn (fun a=>num a u/normF a u) (Ico (2:ℝ) 3):=by
 apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 2 3)
 · intro a b;exact (kernelD (by linarith[b.1]) b.2 hu).continuousAt.continuousWithinAt
 · intro a b;have d:=interior_subset b;exact (kernelD (by linarith[d.1]) d.2 hu).hasDerivWithinAt
 · intro a b;exact kernel_pos (interior_subset b).1 (interior_subset b).2 hu
lemma lineD{a:ℝ}(ap:0<a):HasDerivAt line (4*a*(a-2)/(27*(1+a)^4)) a:=by
 have id:=hasDerivAt_id' a;have aa:3*(1+a)≠0:=by positivity
 have cder:=(((hasDerivAt_const a (1:ℝ)).fun_add id).const_mul 3)
 have tder:=(id.const_mul 4).fun_div cder aa
 apply (((tder.fun_pow 2).fun_neg).fun_div (cder.const_mul 4) (mul_ne_zero (by norm_num) aa)).congr_deriv
 field_simp[aa,show 1+a≠0 by positivity] <;> ring_nf <;> field_simp[show 3+a*3≠0 by positivity] <;> ring
lemma lmono:StrictMonoOn line (Ico (2:ℝ) 3):=by
 apply strictMonoOn_of_deriv_pos (convex_Ico 2 3)
 · intro a b;exact (lineD (by linarith[b.1])).continuousAt.continuousWithinAt
 · intro a b;rw[interior_Ico] at b;have ap:0<a:=by linarith[b.1]
   rw[(lineD ap).deriv];exact div_pos (mul_pos (by positivity) (sub_pos.mpr b.1)) (by positivity)
theorem strict_quartic:StrictMonoOn q4 (Ico (2:ℝ) 3):=by
 intro a ba b bb lt
 apply add_lt_add_of_lt_of_le (lmono ba bb lt)
 exact intervalIntegral.integral_mono_on zero_le_one ((cont (by linarith[ba.1]) ba.2).intervalIntegrable_of_Icc zero_le_one) ((cont (by linarith[bb.1]) bb.2).intervalIntegrable_of_Icc zero_le_one) (fun u hu=>mono_kernel hu ba bb lt.le)
end AdS4CFT3.Planar.Hydro.Variation.Extremal
