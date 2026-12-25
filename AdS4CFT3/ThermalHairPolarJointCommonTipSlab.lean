import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # A single small moving slab for all nearby normal inverses

A positive indicial value and small variation on one
background are insufficient unless the same slab works
for nearby parameters. Joint continuity at the closed
moving tip supplies a common radius on which the
variation from the actual parameter's own indicial
value is uniformly small. This is the geometric source
of a uniform Neumann half-contraction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Filter Set Complex
open scoped Topology

theorem joint_common_small_tip_slab
    {X E:Type*} [TopologicalSpace X] [MetricSpace E]
    {b:X} {f:X×ℝ→E} {c:E}
    (F:Tendsto f (𝓝 b ×ˢ 𝓝[≥](0:ℝ)) (𝓝 c))
    {ε:ℝ} (ep:0<ε):
    ∃a:ℝ,0<a∧∀ᶠ x in 𝓝 b,∀t∈Icc (0:ℝ) a,dist (f (x,t)) (f (x,0))≤ε:=by
  have H:=Metric.tendsto_nhds.mp F (ε/2) (half_pos ep)
  obtain ⟨U,UN,V,VN,J⟩:=Filter.mem_prod_iff.mp H
  have VP:V∈𝓝[>](0:ℝ):=nhdsWithin_mono _ Ioi_subset_Ici_self VN
  obtain ⟨a,ap,av⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp VP
  have zero:0∈V:=mem_of_mem_nhdsWithin self_mem_Ici VN
  refine ⟨a/2,half_pos ap,?_⟩
  filter_upwards [UN] with x hx
  intro t ht
  have tV:t∈V:=by
    rcases eq_or_lt_of_le ht.1 with e|h
    · simpa [←e] using zero
    · exact av ⟨h,ht.2.trans_lt (half_lt_self ap)⟩
  have h1:dist (f (x,t)) c<ε/2:=J (show (x,t)∈U×ˢV from ⟨hx,tV⟩)
  have h0:dist (f (x,0)) c<ε/2:=J (show (x,0)∈U×ˢV from ⟨hx,zero⟩)
  have d:=dist_triangle (f (x,t)) c (f (x,0))
  rw [dist_comm c] at d
  linarith

theorem joint_common_Mellin_half_variation
    {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℂ} {c:ℂ}
    (cp:0<c.re)
    (F:Tendsto f (𝓝 b ×ˢ 𝓝[≥](0:ℝ)) (𝓝 c)):
    ∃a:ℝ,0<a∧∀ᶠ x in 𝓝 b,0<(f (x,0)).re∧
      ∀t∈Icc (0:ℝ) a,‖f (x,t)-f (x,0)‖≤(f (x,0)).re/2:=by
  obtain ⟨a,ap,A⟩:=joint_common_small_tip_slab F (by positivity:0<c.re/4)
  have Q:Tendsto (fun x=>f (x,0)) (𝓝 b) (𝓝 c):=by
    have N:Tendsto (fun _:X=>(0:ℝ)) (𝓝 b) (𝓝[≥](0:ℝ)):=tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds,Eventually.of_forall fun _=>self_mem_Ici⟩
    have T:Tendsto (fun x:X=>(x,(0:ℝ))) (𝓝 b) (𝓝 b ×ˢ 𝓝[≥](0:ℝ)):=tendsto_id.prodMk N
    exact F.comp T
  have re: Tendsto (fun x=>(f (x,0)).re) (𝓝 b) (𝓝 c.re):=continuous_re.continuousAt.tendsto.comp Q
  refine ⟨a,ap,?_⟩
  filter_upwards [A,re.eventually (Ioi_mem_nhds (half_lt_self cp))] with x H h
  refine ⟨(half_pos cp).trans h,?_⟩
  intro t ht
  rw [←dist_eq_norm]
  exact (H t ht).trans (by linarith)

#print axioms joint_common_small_tip_slab
#print axioms joint_common_Mellin_half_variation
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

