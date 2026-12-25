import AdS4CFT3.ThermalHairHomogeneousRealBFPair

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem positive_real_BF_product_global
    {R n:ℝ} (Rp:0<R) {s U x w:ℝ→ℝ}
    (H:RealBFPair R n s U x w) (sp:∀r>R,0<s r)
    (positive:∀r>R,0<n^2+U r)
    (tip:∀ᶠ r in 𝓝[>]R,0<x r∧0<w r):
    ∀r>R,0<x r*w r:=by
  let F:=fun r=>x r*w r
  have J(r:ℝ)(hr:R<r):HasDerivAt F
      (r/s r*(w r)^2+(n^2+U r)/(r*s r)*(x r)^2) r:=real_BF_pair_product_jet H hr
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R) (fun r hr=>(J r hr).continuousAt.continuousWithinAt)
    · intro r hr
      rw [interior_Ioi] at hr
      exact (J r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      rw [(J r hr).deriv]
      exact add_nonneg (mul_nonneg (div_nonneg (Rp.trans hr).le (sp r hr).le) (sq_nonneg _))
        (mul_nonneg (div_nonneg (positive r hr).le (mul_nonneg (Rp.trans hr).le (sp r hr).le)) (sq_nonneg _))
  have Fpos(r:ℝ)(hr:R<r):0<F r:=by
    have near : ∀ᶠ t in 𝓝[>]R, t ∈ Ioo R r := Ioo_mem_nhdsGT hr
    obtain ⟨t,ht⟩:=(near.and tip).exists
    exact (mul_pos ht.2.1 ht.2.2).trans_le (mono ht.1.1 hr ht.1.2.le)
  exact Fpos
#print axioms positive_real_BF_product_global
end AdS4CFT3.Scalar.Thermal.Homogeneous
