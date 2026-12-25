import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # Joint continuous extension of the actual regularized horizon coefficients

Individual horizon limits together with a joint
background/positive-distance limit determine the
continuous family of true horizon values. The continuous
extension to the closed moving tip is therefore not an
extra family hypothesis. This is needed for treating the
actual physical coefficient paths as continuous maps on a
fixed compact slab before taking their sup-norm limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter
open scoped Topology

def closedMovingTip {X E:Type*} (boundary:X→E) (f:X×ℝ→E) (w:X×ℝ):E:=
  if w.2=0 then boundary w.1 else f w

theorem joint_tip_boundary_values_tendsto
    {X E:Type*} [TopologicalSpace X] [MetricSpace E] {b:X} {L:E}
    {f:X×ℝ→E} {g:X→E}
    (Q:Tendsto f (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 L))
    (I:∀ᶠ x in 𝓝 b,Tendsto (fun t=>f (x,t)) (𝓝[>](0:ℝ)) (𝓝 (g x))):
    Tendsto g (𝓝 b) (𝓝 L):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have H:=Metric.tendsto_nhds.mp Q (ε/2) (half_pos ep)
  obtain ⟨U,UN,V,VN,rect⟩:=Filter.mem_prod_iff.mp H
  filter_upwards [UN,I] with x ux ix
  have W:∀ᶠ t in 𝓝[>](0:ℝ),dist (f (x,t)) L≤ε/2:=by
    filter_upwards [VN] with t vt
    exact (rect (show (x,t)∈U×ˢV from ⟨ux,vt⟩)).le
  have D:Tendsto (fun t=>dist (f (x,t)) L) (𝓝[>](0:ℝ)) (𝓝 (dist (g x) L)):=
    ix.dist tendsto_const_nhds
  exact (le_of_tendsto D W).trans_lt (half_lt_self ep)

theorem joint_closed_moving_tip_tendsto
    {X E:Type*} [TopologicalSpace X] [MetricSpace E] {b:X} {L:E}
    {f:X×ℝ→E} {g:X→E}
    (Q:Tendsto f (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 L))
    (I:∀ᶠ x in 𝓝 b,Tendsto (fun t=>f (x,t)) (𝓝[>](0:ℝ)) (𝓝 (g x))):
    Tendsto (closedMovingTip g f) (𝓝 b ×ˢ 𝓝[≥](0:ℝ)) (𝓝 L):=by
  have G:=joint_tip_boundary_values_tendsto Q I
  have eq:Ici (0:ℝ)=insert 0 (Ioi 0):=by rw [insert_Ioi]
  rw [eq,nhdsWithin_insert,prod_sup]
  apply tendsto_sup.mpr
  constructor
  · have fr:Tendsto (Prod.fst:X×ℝ→X) (𝓝 b ×ˢ pure (0:ℝ)) (𝓝 b):=tendsto_fst
    apply (G.comp fr).congr'
    have h:∀ᶠ w:X×ℝ in (𝓝 b ×ˢ pure (0:ℝ)),w.2=0:=(tendsto_snd:Tendsto (Prod.snd:X×ℝ→ℝ) (𝓝 b ×ˢ pure (0:ℝ)) (pure 0)).eventually (show ∀ᶠ t:ℝ in pure 0,t=0 by simp)
    filter_upwards [h] with w hw
    simp [closedMovingTip,hw]
  · apply Q.congr'
    have h:∀ᶠ w:X×ℝ in (𝓝 b ×ˢ 𝓝[>](0:ℝ)),0<w.2:=tendsto_snd.eventually (self_mem_nhdsWithin:Ioi (0:ℝ)∈𝓝[>](0:ℝ))
    filter_upwards [h] with w hw
    simp [closedMovingTip,hw.ne']

#print axioms joint_closed_moving_tip_tendsto
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

