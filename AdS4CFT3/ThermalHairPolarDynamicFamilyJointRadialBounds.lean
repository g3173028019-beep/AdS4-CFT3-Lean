import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic

/-! # Uniform real radial bounds for a moving-horizon family

With t=r−R(x)>0, joint tip/UV estimates control the
open radial ends for all x in a common neighborhood.
Joint continuity at (b,t) on the finite middle
annulus and compact extreme values give a global
uniform bound over all nearby exterior rays. A
strictly positive leading spectral weight at the
reference plus uniform positive end limits similarly
has a positive floor. This upgrades the existing
individual-background potential comparison to one
uniformly usable along the nonlinear family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set
open scoped Topology

theorem family_radial_joint_uniform_bound
    {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ}
    (C:∀t>0,ContinuousAt f (b,t))
    {I U:ℝ} (Ip:0≤I) (Up:0≤U)
    (IR:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),‖f w‖≤I)
    (UV:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,‖f w‖≤U):
    ∃K:ℝ,0≤K∧∀ᶠ x in 𝓝 b,∀t>0,‖f (x,t)‖≤K:=by
  obtain ⟨I₁,I₁N,I₂,I₂N,Iall⟩:=Filter.mem_prod_iff.mp IR
  obtain ⟨U₁,U₁N,U₂,U₂N,Uall⟩:=Filter.mem_prod_iff.mp UV
  obtain ⟨a,ap,i⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp I₂N
  obtain ⟨B,ub⟩:=eventually_atTop.mp U₂N
  let c:=max a B
  have ne:(Icc a c).Nonempty:=⟨a,le_rfl,le_max_left a B⟩
  have C0:ContinuousOn (fun t=>‖f (b,t)‖) (Icc a c):=by
    intro t ht
    exact ((C t (ap.trans_le ht.1)).comp (continuous_const.prodMk continuous_id).continuousAt).norm.continuousWithinAt
  obtain ⟨t0,t0m,M⟩:=isCompact_Icc.exists_isMaxOn ne C0
  let K0:=‖f (b,t0)‖+1
  have K0p:0<K0:=by dsimp [K0];positivity
  have Ann:∀ᶠ x in 𝓝 b,∀t∈Icc a c,‖f (x,t)‖<K0:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have e:‖f (b,t)‖<K0:=(M ht).trans_lt (lt_add_one _)
    exact (C t (ap.trans_le ht.1)).norm.tendsto.eventually (Iio_mem_nhds e)
  let K:=max (max I U) K0
  refine ⟨K,le_of_lt (K0p.trans_le (le_max_right _ _)),?_⟩
  filter_upwards [I₁N,U₁N,Ann] with x ix ux ax
  intro t tp
  by_cases ta:t<a
  · exact (Iall (show (x,t)∈I₁×ˢI₂ from ⟨ix,i ⟨tp,ta⟩⟩)).trans ((le_max_left I U).trans (le_max_left _ _))
  · by_cases tc:c≤t
    · exact (Uall (show (x,t)∈U₁×ˢU₂ from ⟨ux,ub t ((le_max_right a B).trans tc)⟩)).trans ((le_max_right I U).trans (le_max_left _ _))
    · exact (ax t ⟨le_of_not_gt ta,le_of_not_ge tc⟩).le.trans (le_max_right _ _)

theorem family_radial_joint_positive_floor
    {X:Type*} [TopologicalSpace X] {b:X} {f:X×ℝ→ℝ}
    (C:∀t>0,ContinuousAt f (b,t))
    (ref:∀t>0,0<f (b,t))
    {I U:ℝ} (Ip:0<I) (Up:0<U)
    (IR:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ 𝓝[>](0:ℝ),I≤f w)
    (UV:∀ᶠ w:X×ℝ in 𝓝 b ×ˢ atTop,U≤f w):
    ∃m:ℝ,0<m∧∀ᶠ x in 𝓝 b,∀t>0,m≤f (x,t):=by
  obtain ⟨I₁,I₁N,I₂,I₂N,Iall⟩:=Filter.mem_prod_iff.mp IR
  obtain ⟨U₁,U₁N,U₂,U₂N,Uall⟩:=Filter.mem_prod_iff.mp UV
  obtain ⟨a,ap,i⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp I₂N
  obtain ⟨B,ub⟩:=eventually_atTop.mp U₂N
  let c:=max a B
  have ne:(Icc a c).Nonempty:=⟨a,le_rfl,le_max_left a B⟩
  have C0:ContinuousOn (fun t=>f (b,t)) (Icc a c):=by
    intro t ht
    exact ((C t (ap.trans_le ht.1)).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨t0,t0m,M⟩:=isCompact_Icc.exists_isMinOn ne C0
  let m0:=f (b,t0)/2
  have m0p:0<m0:=half_pos (ref t0 (ap.trans_le t0m.1))
  have Ann:∀ᶠ x in 𝓝 b,∀t∈Icc a c,m0<f (x,t):=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have e:m0<f (b,t):=(half_lt_self (ref t0 (ap.trans_le t0m.1))).trans_le (M ht)
    exact (C t (ap.trans_le ht.1)).tendsto.eventually (Ioi_mem_nhds e)
  let m:=min (min I U) m0
  refine ⟨m,lt_min (lt_min Ip Up) m0p,?_⟩
  filter_upwards [I₁N,U₁N,Ann] with x ix ux ax
  intro t tp
  by_cases ta:t<a
  · exact ((min_le_left _ _).trans (min_le_left I U)).trans (Iall (show (x,t)∈I₁×ˢI₂ from ⟨ix,i ⟨tp,ta⟩⟩))
  · by_cases tc:c≤t
    · exact ((min_le_left _ _).trans (min_le_right I U)).trans (Uall (show (x,t)∈U₁×ˢU₂ from ⟨ux,ub t ((le_max_right a B).trans tc)⟩))
    · exact (min_le_right _ _).trans (ax t ⟨le_of_not_gt ta,le_of_not_ge tc⟩).le

#print axioms family_radial_joint_uniform_bound
#print axioms family_radial_joint_positive_floor
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
