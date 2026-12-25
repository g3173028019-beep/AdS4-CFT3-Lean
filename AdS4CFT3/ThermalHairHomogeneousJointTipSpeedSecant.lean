import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Uniform secant limit at a moving regular horizon

If a family vanishes at the moving tip, its actual
ordinary radial derivatives approach one common value
jointly in parameter and positive tip distance. The
normalized speed S/t then has the same joint limit by
a uniform small rectangle and the mean value theorem.
This provides the missing joint horizon inverse-speed
normalization rather than relying on pointwise limits
of different radial problems.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem joint_tip_secant_rate
    {X:Type*} [TopologicalSpace X] {b:X} {a k:ℝ} (ap:0<a)
    {A f:X→ℝ→ℝ}
    (C:∀ᶠ x in 𝓝 b,ContinuousOn (A x) (Icc 0 a)∧A x 0=0∧
      ∀t∈Ioo (0:ℝ) a,HasDerivAt (A x) (f x t) t)
    (F:Tendsto (fun w:X×ℝ=>f w.1 w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 k)):
    Tendsto (fun w:X×ℝ=>A w.1 w.2/w.2) (𝓝 b ×ˢ 𝓝[>](0:ℝ)) (𝓝 k):=by
  let L:Filter (X×ℝ):=𝓝 b ×ˢ 𝓝[>](0:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have H:=Metric.tendsto_nhds.mp F ε ep
  obtain ⟨U,UN,V,VN,rectangle⟩:=Filter.mem_prod_iff.mp H
  obtain ⟨v,vp,vi⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp VN
  let q:=min a v
  have qp:0<q:=lt_min ap vp
  have fr:Tendsto (Prod.fst:X×ℝ→X) L (𝓝 b):=tendsto_fst
  have C0:=fr.eventually C
  have U0:=fr.eventually UN
  have V0:∀ᶠ w:X×ℝ in L,w.2∈Ioo (0:ℝ) q:=tendsto_snd.eventually (Ioo_mem_nhdsGT qp)
  filter_upwards [C0,U0,V0] with w ⟨AC,A0,AJ⟩ wu wt
  have ic:Icc (0:ℝ) w.2⊆Icc (0:ℝ) a:=fun t ht=>⟨ht.1,ht.2.trans (wt.2.le.trans (min_le_left a v))⟩
  have io:Ioo (0:ℝ) w.2⊆Ioo (0:ℝ) a:=fun t ht=>⟨ht.1,ht.2.trans (wt.2.trans_le (min_le_left a v))⟩
  obtain ⟨t,ht,te⟩:=exists_hasDerivAt_eq_slope (A w.1) (f w.1) wt.1 (AC.mono ic) (fun t ht=>AJ t (io ht))
  have e:dist (f w.1 t) k<ε:=
    rectangle (show (w.1,t)∈U×ˢV from ⟨wu,vi ⟨ht.1,(ht.2.trans wt.2).trans_le (min_le_right a v)⟩⟩)
  rw [te,A0,sub_zero] at e
  simpa only [sub_zero] using e

#print axioms joint_tip_secant_rate
end AdS4CFT3.Scalar.Thermal.Homogeneous

