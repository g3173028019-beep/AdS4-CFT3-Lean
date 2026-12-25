import AdS4CFT3.HydroQuarticBound
/-! # Precise near-extremal logarithm in a genuine shear pole coefficient
At fixed nonextremal charge the dispersion is holomorphic, but its fourth
momentum coefficient diverges like (1/216) log(1/(3-Q²)). This is a proven
nonuniformity, not a claim about a QNM's expansion at exactly zero temperature. -/
noncomputable section
set_option maxHeartbeats 670000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Variation.Extremal
lemma posmodel{a u:ℝ}(a1:a<3)(hu:u∈Icc (0:ℝ) 1):0<model a u:=by unfold model δ z;linarith[hu.2]
lemma cont{a:ℝ}(a0:0<a)(a1:a<3):ContinuousOn (fun u=>num a u/normF a u) (Icc 0 1):=by
 have n:Continuous (num a):=by unfold num;fun_prop
 have g:Continuous (normF a):=by unfold normF;fun_prop
 exact n.continuousOn.div g.continuousOn (fun u hu=>(Hor.RN.Core.gpos a1 hu).ne')
lemma analytic_model_integral{a:ℝ}(a1:a<3):
 (∫u in (0:ℝ)..1,(1/36:ℝ)/model a u)=(1/216)*(Real.log (δ a+6)-Real.log (δ a)):=by
 have ca:ContinuousOn (fun u=>(1/36:ℝ)/model a u) (Icc 0 1):=continuousOn_const.div (show ContinuousOn (model a) _ by unfold model z;fun_prop) (fun u hu=>(posmodel a1 hu).ne')
 have md(u:ℝ):HasDerivAt (model a) (-6) u:=by
   apply ((hasDerivAt_const u (δ a)).fun_add (((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).const_mul 6)).congr_deriv;ring
 have d(u:ℝ)(hu:u∈uIcc (0:ℝ) 1):HasDerivAt (fun v=>(-1/216:ℝ)*Real.log (model a v)) ((1/36:ℝ)/model a u) u:=by
   rw[uIcc_of_le zero_le_one] at hu
   apply (((md u).log (posmodel a1 hu).ne').const_mul _).congr_deriv;ring
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt d (ca.intervalIntegrable_of_Icc zero_le_one)]
 simp[model,z];ring
lemma quartic_bound{a:ℝ}(a0:2≤a)(a1:a<3):
 |q4 a-(1/216)*(Real.log (δ a+6)-Real.log (δ a))|≤11:=by
 have aa:0<a:=by linarith
 have bb:ContinuousOn (fun u=>(1/36:ℝ)/model a u) (Icc 0 1):=continuousOn_const.div (show ContinuousOn (model a) _ by unfold model z;fun_prop) (fun u hu=>(posmodel a1 hu).ne')
 have e:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=(10:ℝ)) (f:=fun u=>num a u/normF a u-(1/36)/model a u) (fun u hu=>by
   rw[uIoc_of_le zero_le_one] at hu;exact pointwise a0 a1 ⟨hu.1.le,hu.2⟩)
 rw[intervalIntegral.integral_sub ((cont aa a1).intervalIntegrable_of_Icc zero_le_one) (bb.intervalIntegrable_of_Icc zero_le_one),analytic_model_integral a1,Real.norm_eq_abs] at e
 norm_num at e
 have cc:9≤c a:=by unfold c;linarith
 have tt:0≤t a:=by unfold t;exact div_nonneg (by positivity) (by linarith)
 have tu:t a≤1:=by unfold t;apply (div_le_one (by linarith:0<c a)).mpr;unfold c;linarith
 have b0:0≤(t a)^2/(4*c a):=div_nonneg (sq_nonneg _) (by linarith)
 have b1:(t a)^2/(4*c a)≤1:=by apply (div_le_one (by linarith:0<4*c a)).mpr;linarith[pow_le_one₀ tt tu (n:=2)]
 have ce:=abs_le.mp e;apply abs_le.mpr;unfold q4;rw[neg_div];constructor <;> linarith[ce.1,ce.2]
def ell(a:ℝ):= -Real.log (δ a)
lemma eventually_charge:∀ᶠa:ℝ in 𝓝[<]3,2≤a ∧ a<3:=by
 filter_upwards[mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(2:ℝ)<3)),self_mem_nhdsWithin (s:=Iio (3:ℝ))] with a h k using ⟨le_of_lt h,k⟩
lemma bounded:∀ᶠa:ℝ in 𝓝[<]3,|q4 a-(1/216)*ell a|≤12:=by
 filter_upwards[eventually_charge] with a x
 have dp:0<δ a:=sub_pos.mpr x.2
 have dl:δ a≤1:=by unfold δ;linarith[x.1]
 have lo:0≤Real.log (δ a+6):=Real.log_nonneg (by linarith)
 have hi:Real.log (δ a+6)≤7:=by linarith[Real.log_le_sub_one_of_pos (by linarith:0<δ a+6)]
 have bb:=abs_le.mp (quartic_bound x.1 x.2);apply abs_le.mpr;unfold ell;constructor <;> linarith[bb.1,bb.2]
lemma ell_top:Tendsto ell (𝓝[<]3) atTop:=by
 have d:Tendsto δ (𝓝[<](3:ℝ)) (𝓝[>]0):=by
   apply tendsto_nhdsWithin_iff.mpr
   constructor
   · have e:Tendsto δ (𝓝 (3:ℝ)) (𝓝 (δ 3)):=(continuous_const.sub continuous_id).continuousAt.tendsto
     have z:δ 3=0:=sub_self 3;rw[z] at e;exact e.mono_left nhdsWithin_le_nhds
   · filter_upwards[self_mem_nhdsWithin (s:=Iio (3:ℝ))] with a h using (show 0<δ a from sub_pos.mpr (show a<3 from h))
 exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp d)
theorem quartic_log:Tendsto (fun a:ℝ=>q4 a/ell a) (𝓝[<]3) (𝓝 (1/216)):=by
 have dn:=ell_top.const_div_atTop (12:ℝ)
 have up:Tendsto (fun a:ℝ=>(1/216:ℝ)+12/ell a) (𝓝[<]3) (𝓝 (1/216)):=by simpa using dn.const_add (1/216:ℝ)
 have lo:Tendsto (fun a:ℝ=>(1/216:ℝ)-12/ell a) (𝓝[<]3) (𝓝 (1/216)):=by simpa using tendsto_const_nhds.sub dn
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
 · filter_upwards[bounded,ell_top.eventually_gt_atTop 0] with a b e;apply (le_div_iff₀ e).mpr
   have t:=abs_le.mp b;field_simp[e.ne'];nlinarith[t.1]
 · filter_upwards[bounded,ell_top.eventually_gt_atTop 0] with a b e;apply (div_le_iff₀ e).mpr
   have t:=abs_le.mp b;field_simp[e.ne'];nlinarith[t.2]
theorem divergence:Tendsto q4 (𝓝[<](3:ℝ)) atTop:=by
 apply tendsto_atTop.2;intro b
 filter_upwards[bounded,ell_top.eventually_ge_atTop (216*(b+12))] with a e l
 have d:=abs_le.mp e;linarith[d.1]
end AdS4CFT3.Planar.Hydro.Variation.Extremal
