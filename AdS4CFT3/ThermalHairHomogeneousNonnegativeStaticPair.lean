import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Nonnegative cooperative system from a zero normal and positive value tip

A true static BF-deformed system starts with x_H>0 and w_H=0.
Even when the effective potential only is nonnegative, the
product xw is nonnegative by its derivative and tip limit.
Then (x²)'=2 a xw≥0, so x cannot reach zero and continuity
preserves its positive tip sign. Consequently the normal w
is nonnegative and monotone. A positive b at one exterior
point forces its finite terminal limit strictly positive.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem nonnegative_cooperative_static_pair
    {R c:ℝ} (cp:0<c) {x w a b:ℝ→ℝ}
    (X:∀r>R,HasDerivAt x (a r*w r) r) (W:∀r>R,HasDerivAt w (b r*x r) r)
    (ap:∀r>R,0<a r) (bn:∀r>R,0≤b r)
    (xt:Tendsto x (𝓝[>]R) (𝓝 c)) (wt:Tendsto w (𝓝[>]R) (𝓝 0)):
    (∀r>R,c≤x r∧0≤w r)∧MonotoneOn w (Ioi R):=by
  have J(r:ℝ)(hr:R<r):HasDerivAt (fun t=>x t*w t) (a r*(w r)^2+b r*(x r)^2) r:=by
    apply ((X r hr).mul (W r hr)).congr_deriv
    ring
  have mono:MonotoneOn (fun t=>x t*w t) (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J r hr).deriv]
      exact add_nonneg (mul_nonneg (ap r hr).le (sq_nonneg _)) (mul_nonneg (bn r hr) (sq_nonneg _))
  have product:Tendsto (fun t=>x t*w t) (𝓝[>]R) (𝓝 0):=by simpa using xt.mul wt
  have pw(r:ℝ)(hr:R<r):0≤x r*w r:=by
    apply le_of_tendsto product
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact mono ht.1 hr ht.2.le
  have JS(r:ℝ)(hr:R<r):HasDerivAt (fun t=>(x t)^2) (2*a r*(x r*w r)) r:=by
    apply ((X r hr).pow 2).congr_deriv
    ring
  have ms:MonotoneOn (fun t=>(x t)^2) (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(JS r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (JS r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(JS r hr).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (ap r hr).le) (pw r hr)
  have sqbound(r:ℝ)(hr:R<r):c^2≤(x r)^2:=by
    apply le_of_tendsto (xt.pow 2)
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    exact ms ht.1 hr ht.2.le
  have ne(r:ℝ)(hr:R<r):x r≠0:=by
    intro e
    have h:=sqbound r hr
    rw [e,zero_pow (by norm_num:2≠0)] at h
    exact (sq_pos_of_pos cp).not_ge h
  have xp(r:ℝ)(hr:R<r):0<x r:=by
    by_contra! bad
    have near:∀ᶠ t in 𝓝[>]R,t∈Ioo R r:=Ioo_mem_nhdsGT hr
    have tip:∀ᶠ t in 𝓝[>]R,0<x t:=xt.eventually (Ioi_mem_nhds cp)
    obtain ⟨t,ht⟩:=(near.and tip).exists
    have co:ContinuousOn x (Icc t r):=fun q hq=>(X q (ht.1.1.trans_le hq.1)).continuousAt.continuousWithinAt
    obtain ⟨q,hq,hq0⟩:=intermediate_value_Icc' ht.1.2.le co (show 0∈Icc (x r) (x t) from ⟨bad,ht.2.le⟩)
    exact ne q (ht.1.1.trans_le hq.1) hq0
  have wm:MonotoneOn w (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(W r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (W r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(W r hr).deriv]
      exact mul_nonneg (bn r hr) (xp r hr).le
  refine ⟨fun r hr=>⟨?_,?_⟩,wm⟩
  · exact (sq_le_sq₀ cp.le (xp r hr).le).mp (sqbound r hr)
  · exact ((mul_nonneg_iff.mp (pw r hr)).resolve_right (fun h=>(xp r hr).not_ge h.1)).2

theorem positive_terminal_of_strict_static_load
    {R c L:ℝ} (cp:0<c) {x w a b:ℝ→ℝ}
    (X:∀r>R,HasDerivAt x (a r*w r) r) (W:∀r>R,HasDerivAt w (b r*x r) r)
    (ap:∀r>R,0<a r) (bn:∀r>R,0≤b r)
    (xt:Tendsto x (𝓝[>]R) (𝓝 c)) (wt:Tendsto w (𝓝[>]R) (𝓝 0))
    (uv:Tendsto w atTop (𝓝 L)) (strict:∃r>R,0<b r):
    0<L:=by
  obtain ⟨pos,mono⟩:=nonnegative_cooperative_static_pair cp X W ap bn xt wt
  have upper(r:ℝ)(hr:R<r):w r≤L:=by
    apply ge_of_tendsto uv
    filter_upwards [eventually_gt_atTop r] with y hy
    exact mono hr (hr.trans hy) hy.le
  obtain ⟨r,rr,br⟩:=strict
  by_contra! nonpos
  have wzero(t:ℝ)(hr:R<t):w t=0:=le_antisymm ((upper t hr).trans nonpos) (pos t hr).2
  have J:HasDerivAt w 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds rr] with t ht;exact wzero t ht)
  have e: b r*x r=0:=(W r rr).unique J
  exact (mul_pos br (cp.trans_le (pos r rr).1)).ne' e

#print axioms nonnegative_cooperative_static_pair
#print axioms positive_terminal_of_strict_static_load
end AdS4CFT3.Scalar.Thermal.Homogeneous
