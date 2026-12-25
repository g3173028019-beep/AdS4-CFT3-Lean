import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # One high-angle cutoff for a whole neighboring family

The radial coordinate here is t=r−R(x)>0, so the moving
physical horizon is always t=0. Require genuine joint
eventual positivity at the two open radial ends in the
background parameter, radial distance and inverse angle.
On each finite annulus the ordinary joint near-n=0
positivity can be uniformized by compactness. The three
regions produce a single small inverse-angle cutoff on
a whole neighborhood of the reference, not a separate
L(x) for each background. No spectral data are assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set
open scoped Topology

theorem family_high_angle_three_regions
    {X:Type*} [TopologicalSpace X] {b:X} {P:X→ℝ→ℝ→Prop}
    (IR:∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ 𝓝[>](0:ℝ)) ×ˢ 𝓝[>](0:ℝ),P v.1.1 v.1.2 v.2)
    (UV:∀ᶠ v:(X×ℝ)×ℝ in (𝓝 b ×ˢ atTop) ×ˢ 𝓝[>](0:ℝ),P v.1.1 v.1.2 v.2)
    (ann:∀t>0,∀ᶠ v:(X×ℝ)×ℝ in 𝓝 ((b,0),t),P v.1.1 v.2 v.1.2):
    ∃ε:ℝ,0<ε∧∀ᶠ x in 𝓝 b,∀t>0,∀n:ℝ,0<n→n<ε→P x t n:=by
  obtain ⟨IRxy,IRxyN,IRn,IRnN,IRall⟩:=Filter.mem_prod_iff.mp IR
  obtain ⟨IRx,IRxN,IRt,IRtN,IRinc⟩:=Filter.mem_prod_iff.mp IRxyN
  obtain ⟨UVxy,UVxyN,UVn,UVnN,UVall⟩:=Filter.mem_prod_iff.mp UV
  obtain ⟨UVx,UVxN,UVt,UVtN,UVinc⟩:=Filter.mem_prod_iff.mp UVxyN
  obtain ⟨a,ap,air⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp IRtN
  obtain ⟨C,cuv⟩:=eventually_atTop.mp UVtN
  obtain ⟨εI,εIp,nir⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp IRnN
  obtain ⟨εU,εUp,nuv⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp UVnN
  let c:=max a C
  have Ann:∀ᶠ v:X×ℝ in 𝓝 (b,(0:ℝ)),∀t∈Icc a c,P v.1 t v.2:=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht=>ann t (ap.trans_le ht.1))
  rw [nhds_prod_eq] at Ann
  obtain ⟨AX,AXN,AN,ANN,Aall⟩:=Filter.mem_prod_iff.mp Ann
  obtain ⟨εA,εAp,na⟩:=Metric.mem_nhds_iff.mp ANN
  let ε:=min εA (min εI εU)
  have ep:0<ε:=lt_min εAp (lt_min εIp εUp)
  refine ⟨ε,ep,?_⟩
  filter_upwards [IRxN,UVxN,AXN] with x ix ux ax
  intro t tp n np nε
  have nI:n<εI:=nε.trans_le ((min_le_right εA _).trans (min_le_left _ _))
  have nU:n<εU:=nε.trans_le ((min_le_right εA _).trans (min_le_right _ _))
  have nA:n<εA:=nε.trans_le (min_le_left _ _)
  by_cases h:t<a
  · have xt:(x,t)∈IRxy:=IRinc (show (x,t)∈IRx×ˢIRt from ⟨ix,air ⟨tp,h⟩⟩)
    have hn:n∈IRn:=nir ⟨np,nI⟩
    exact IRall (show ((x,t),n)∈IRxy×ˢIRn from ⟨xt,hn⟩)
  · by_cases u:c≤t
    · have xt:(x,t)∈UVxy:=UVinc (show (x,t)∈UVx×ˢUVt from ⟨ux,cuv t ((le_max_right a C).trans u)⟩)
      have hn:n∈UVn:=nuv ⟨np,nU⟩
      exact UVall (show ((x,t),n)∈UVxy×ˢUVn from ⟨xt,hn⟩)
    · have nball:n∈Metric.ball 0 εA:=by simp [Metric.mem_ball,Real.dist_eq,abs_of_pos np,nA]
      exact Aall (show (x,n)∈AX×ˢAN from ⟨ax,na nball⟩) t ⟨le_of_not_gt h,le_of_not_ge u⟩

theorem family_high_angle_cutoff_from_inverse
    {X:Type*} [TopologicalSpace X] {b:X} {P:X→ℝ→ℝ→Prop}
    {ε:ℝ} (ep:0<ε)
    (A:∀ᶠ x in 𝓝 b,∀t>0,∀n:ℝ,0<n→n<ε→P x t n):
    ∃L:ℝ,0<L∧∀ᶠ x in 𝓝 b,∀t>0,∀lam>L,P x t lam⁻¹:=by
  refine ⟨ε⁻¹,inv_pos.mpr ep,?_⟩
  filter_upwards [A] with x a
  intro t tp lam hl
  have lp:0<lam:=(inv_pos.mpr ep).trans hl
  exact a t tp lam⁻¹ (inv_pos.mpr lp) ((inv_lt_comm₀ lp ep).mpr hl)

#print axioms family_high_angle_three_regions
#print axioms family_high_angle_cutoff_from_inverse
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
