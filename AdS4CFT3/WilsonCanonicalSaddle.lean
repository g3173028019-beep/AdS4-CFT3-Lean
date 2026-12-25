import AdS4CFT3.WilsonAiry
import Mathlib.Analysis.Calculus.DSlope
/-! # The first canonical inverse-square-root term of shifted Airy actions
Rationalizing shifted roots, rather than merely taking an equivalent saddle,
is essential for the coefficient at fixed ABJM rank N. -/
noncomputable section
namespace AdS4CFT3.Wilson
open Filter
open scoped Topology
def SqrtJet (f:ℝ→ℝ)(a:ℝ):Prop:=Tendsto f atTop (𝓝 1) ∧
  Tendsto (fun x=>Real.sqrt x*(f x-1)) atTop (𝓝 a)
theorem SqrtJet.mul {f g:ℝ→ℝ}{a b:ℝ}(hf:SqrtJet f a)(hg:SqrtJet g b):
    SqrtJet (fun x=>f x*g x) (a+b):=by
  constructor
  · simpa only [mul_one] using hf.1.mul hg.1
  · have h:=(hf.2.mul hg.1).add hg.2;simp only [mul_one] at h
    exact h.congr fun x=>by ring
theorem SqrtJet.div {f g:ℝ→ℝ}{a b:ℝ}(hf:SqrtJet f a)(hg:SqrtJet g b):
    SqrtJet (fun x=>f x/g x) (a-b):=by
  constructor
  · simpa only [Pi.div_def,div_one] using hf.1.div hg.1 one_ne_zero
  · have h:=(hf.2.sub hg.2).div hg.1 one_ne_zero;simp only [div_one] at h
    apply h.congr';filter_upwards [hg.1.eventually_ne one_ne_zero] with x hx
    simp only [Pi.div_apply];field_simp [hx] <;> ring
theorem SqrtJet.exp {g:ℝ→ℝ}{a:ℝ}(h0:Tendsto g atTop (𝓝 0))
    (h1:Tendsto (fun x=>Real.sqrt x*g x) atTop (𝓝 a)):
    SqrtJet (fun x=>Real.exp (g x)) a:=by
  constructor
  · simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
  · have hd:(ContinuousAt (dslope Real.exp 0) 0):=continuousAt_dslope_same.mpr Real.differentiableAt_exp
    have h:=h1.mul (hd.tendsto.comp h0)
    simp only [dslope_same,Real.deriv_exp,Real.exp_zero,mul_one] at h
    apply h.congr;intro x
    have H:=sub_smul_dslope Real.exp 0 (g x)
    simp only [sub_zero,smul_eq_mul,Real.exp_zero] at H
    change Real.sqrt x*g x*dslope Real.exp 0 (g x)=_
    rw [mul_assoc,H]
theorem shifted_root_ratio (a:ℝ):
    Tendsto (fun x:ℝ=>Real.sqrt (x-a)/Real.sqrt x) atTop (𝓝 1):=by
  have h:Tendsto (fun x:ℝ=>1-a/x) atTop (𝓝 1):=by
    have hh:Tendsto (fun x:ℝ=>a/x) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    simpa using hh.const_sub 1
  have h':Tendsto (fun x:ℝ=>(x-a)/x) atTop (𝓝 1):=by
    apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx;field_simp [hx.ne']
  have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp h'
  simp only [Real.sqrt_one] at hh
  apply hh.congr';filter_upwards [eventually_ge_atTop a] with x hx
  exact Real.sqrt_div (sub_nonneg.mpr hx) x
private theorem rscale (a b:ℝ):
    Tendsto (fun x:ℝ=>Real.sqrt x/(Real.sqrt (x-a)+Real.sqrt (x-b))) atTop (𝓝 (1/2)):=by
  have h:=(shifted_root_ratio a).add (shifted_root_ratio b)
  have h':=h.inv₀ (by norm_num:(1:ℝ)+1≠0)
  norm_num at h'
  apply h'.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [←add_div,inv_div]
private theorem scaled_gap (a:ℝ): Tendsto
    (fun x:ℝ=>Real.sqrt x*(Real.sqrt (x-a)-Real.sqrt x)) atTop (𝓝 (-a/2)):=by
  have h:=(rscale a 0).const_mul (-a)
  simp only [sub_zero] at h
  convert h.congr' ?_ using 1
  · ring
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (0:ℝ)] with x ha hx
  have hr:=Real.sq_sqrt (sub_nonneg.mpr ha.le);have hs:=Real.sq_sqrt hx.le
  have hp:Real.sqrt (x-a)+Real.sqrt x≠0:=by positivity
  field_simp [hp]
  nlinarith only [hr,hs,congrArg (fun y:ℝ=>Real.sqrt x*y) hr,congrArg (fun y:ℝ=>Real.sqrt x*y) hs]
theorem exponent_jet (a b:ℝ): Tendsto
    (fun x:ℝ=>Real.sqrt x*((2/3:ℝ)*(scale3 (x-a)-scale3 (x-b))-(b-a)*Real.sqrt x)) atTop
    (𝓝 (-(b-a)*(a+b)/4)) := by
  have hz:=((rscale a b).mul ((shifted_sqrt_diff a b).pow 2)).div_const 6
  have h:=((((scaled_gap a).add (scaled_gap b)).div_const 2).add hz).const_mul (b-a)
  convert h.congr' ?_ using 1
  · ring
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  rw [root_gap a b x ha hb];field_simp [show Real.sqrt (x-a)+Real.sqrt (x-b)≠0 by positivity] <;> ring
theorem fourth_jet (a b:ℝ):SqrtJet (fun x=>fourth (x-a)/fourth (x-b)) 0:=by
  refine ⟨shifted_fourth_ratio a b,?_⟩
  have hq (c:ℝ):Tendsto (fun x:ℝ=>fourth (x-c)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (shifted_top c))
  have hs:Tendsto (fun x:ℝ=>fourth (x-a)+fourth (x-b)) atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun x:ℝ=>fourth (x-a)) (fun x=>le_add_of_nonneg_right (Real.sqrt_nonneg _))
    exact hq a
  have hz:Tendsto (fun x:ℝ=>(b-a)/((fourth (x-a)+fourth (x-b))*fourth (x-b))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (hs.atTop_mul_atTop₀ (hq b))
  have h:=(rscale a b).mul hz;simp only [mul_zero] at h
  apply h.congr';filter_upwards [eventually_gt_atTop a,eventually_gt_atTop b] with x ha hb
  let r:=Real.sqrt (x-a);let t:=Real.sqrt (x-b);let s:=fourth (x-a);let u:=fourth (x-b)
  have hr:r^2=x-a:=Real.sq_sqrt (sub_nonneg.mpr ha.le)
  have ht:t^2=x-b:=Real.sq_sqrt (sub_nonneg.mpr hb.le)
  have hsu:s^2=r:=Real.sq_sqrt (Real.sqrt_nonneg _)
  have huu:u^2=t:=Real.sq_sqrt (Real.sqrt_nonneg _)
  have h1:r+t≠0:=by dsimp [r,t];positivity
  have h2:s+u≠0:=by dsimp [s,u,fourth];positivity
  have h3:u≠0:=by dsimp [u,fourth];positivity
  change Real.sqrt x/(r+t)*((b-a)/((s+u)*u))=Real.sqrt x*(s/u-1)
  have hs:(r+t)*(s+u)*(s-u)=b-a:=by
    calc _=(r+t)*(s^2-u^2):=by ring
         _=(r+t)*(r-t):=by rw [hsu,huu]
         _=b-a:=by nlinarith only [hr,ht]
  rw [←hs];field_simp [h1,h2,h3] <;> ring
#print axioms exponent_jet
#print axioms fourth_jet
end AdS4CFT3.Wilson
