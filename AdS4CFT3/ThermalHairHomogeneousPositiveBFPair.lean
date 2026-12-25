import AdS4CFT3.ThermalHairHomogeneousPositiveBFProduct

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem positive_real_BF_pair_global
    {R n:ℝ} (Rp:0<R) {s U x w:ℝ→ℝ}
    (H:RealBFPair R n s U x w) (sp:∀r>R,0<s r)
    (positive:∀r>R,0<n^2+U r)
    (tip:∀ᶠ r in 𝓝[>]R,0<x r∧0<w r):
    ∀r>R,0<x r∧0<w r:=by
  have Fpos:=positive_real_BF_product_global Rp H sp positive tip
  have xne(r:ℝ)(hr:R<r):x r≠0:=by
    intro e
    have h:=Fpos r hr
    rw [e,zero_mul] at h
    exact lt_irrefl _ h
  have wne(r:ℝ)(hr:R<r):w r≠0:=by
    intro e
    have h:=Fpos r hr
    rw [e,mul_zero] at h
    exact lt_irrefl _ h
  have xc:ContinuousOn x (Ioi R):=fun r hr=>(H.field r hr).continuousAt.continuousWithinAt
  have wc:ContinuousOn w (Ioi R):=fun r hr=>(H.normal r hr).continuousAt.continuousWithinAt
  have pos {v:ℝ→ℝ} (cont:ContinuousOn v (Ioi R))
      (ne:∀r>R,v r≠0) (near:∀ᶠ r in 𝓝[>]R,0<v r):∀r>R,0<v r:=by
    intro r hr
    by_contra! bad
    have region : ∀ᶠ t in 𝓝[>]R, t∈Ioo R r:=Ioo_mem_nhdsGT hr
    obtain ⟨t,ht⟩:=(region.and near).exists
    have sub:Icc t r⊆Ioi R:=fun q hq=>ht.1.1.trans_le hq.1
    have e:0∈Icc (v r) (v t):=⟨bad,ht.2.le⟩
    obtain ⟨q,hq,hq0⟩:=intermediate_value_Icc' ht.1.2.le (cont.mono sub) e
    exact ne q (sub hq) hq0
  intro r hr
  exact ⟨pos xc xne (tip.mono fun _ h=>h.1) r hr,pos wc wne (tip.mono fun _ h=>h.2) r hr⟩

#print axioms positive_real_BF_pair_global
end AdS4CFT3.Scalar.Thermal.Homogeneous
