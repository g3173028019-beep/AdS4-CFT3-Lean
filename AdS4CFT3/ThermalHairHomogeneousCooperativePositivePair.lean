import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Cooperative ratio system positivity and strict Wronskian monotonicity from a true positive tip germ. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem positive_cooperative_real_pair
    {R:ℝ} {x w a b:ℝ→ℝ}
    (X:∀r>R,HasDerivAt x (a r*w r) r) (W:∀r>R,HasDerivAt w (b r*x r) r)
    (ap:∀r>R,0<a r) (bp:∀r>R,0<b r)
    (tip:∀ᶠ r in 𝓝[>]R,0<x r∧0<w r):
    (∀r>R,0<x r∧0<w r)∧StrictMonoOn w (Ioi R):=by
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
      exact add_nonneg (mul_nonneg (ap r hr).le (sq_nonneg _)) (mul_nonneg (bp r hr).le (sq_nonneg _))
  have Fpos(r:ℝ)(hr:R<r):0<x r*w r:=by
    have near:∀ᶠ t in 𝓝[>]R,t∈Ioo R r:=Ioo_mem_nhdsGT hr
    obtain ⟨t,ht⟩:=(near.and tip).exists
    exact (mul_pos ht.2.1 ht.2.2).trans_le (mono ht.1.1 hr ht.1.2.le)
  have positive(r:ℝ)(hr:R<r):0<x r∧0<w r:=by
    have xne(q:ℝ)(hq:R<q):x q≠0:=fun z=>(Fpos q hq).ne' (by rw [z,zero_mul])
    have xp:0<x r:=by
      by_contra! bad
      have near:∀ᶠ t in 𝓝[>]R,t∈Ioo R r:=Ioo_mem_nhdsGT hr
      obtain ⟨t,ht⟩:=(near.and tip).exists
      have co:ContinuousOn x (Icc t r):=fun q hq=>(X q (ht.1.1.trans_le hq.1)).continuousAt.continuousWithinAt
      obtain ⟨q,hq,hq0⟩:=intermediate_value_Icc' ht.1.2.le co (show 0∈Icc (x r) (x t) from ⟨bad,ht.2.1.le⟩)
      exact xne q (ht.1.1.trans_le hq.1) hq0
    exact ⟨xp,(mul_pos_iff.mp (Fpos r hr)).resolve_right (fun z=>xp.not_gt z.1) |>.2⟩
  refine ⟨positive,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioi R) (fun r hr=>(W r hr).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioi] at hr
  rw [(W r hr).deriv]
  exact mul_pos (bp r hr) (positive r hr).1


#print axioms positive_cooperative_real_pair
end AdS4CFT3.Scalar.Thermal.Homogeneous
