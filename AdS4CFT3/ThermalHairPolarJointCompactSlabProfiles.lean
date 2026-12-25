import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Joint continuity of true slab coefficients gives sup-norm dependence

The physical normal inverse and coupled horizon update
are bounded operators on continuous profiles over a
compact moving-distance slab. Pointwise continuity along
a varying parameter alone would not suffice. Joint
continuity at every point of the reference compact slab,
including the actual regularized tip, yields sup-norm
continuity into the continuous-map space. The compact
finite-cover argument is the precise input for the
joint affine fixed-point estimate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter
open scoped Topology

theorem joint_compact_profile_norm_continuity
    {X K E:Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] {b:X} (A:X→C(K,E))
    (J:∀t:K,ContinuousAt (fun w:X×K=>A w.1 w.2) (b,t)):
    ContinuousAt A b:=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have hε:0<ε/2:=half_pos ep
  have H(t:K):ContinuousAt (fun w:X×K=>‖A w.1 w.2-A b w.2‖) (b,t):=
    ((J t).sub ((A b).continuous.continuousAt.comp continuous_snd.continuousAt)).norm
  have tube:∀ᶠ s in 𝓝 b,∀t:K,‖A s t-A b t‖<ε/2:=by
    have U:∀ᶠ s in 𝓝 b,∀t∈(Set.univ:Set K),‖A s t-A b t‖<ε/2:=by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t ht
      have H0:Tendsto (fun w:X×K=>‖A w.1 w.2-A b w.2‖) (𝓝 (b,t)) (𝓝 0):=by
        simpa only [sub_self,norm_zero] using (H t).tendsto
      exact H0.eventually (Iio_mem_nhds hε)
    exact U.mono fun _ h t=>h t (Set.mem_univ _)
  filter_upwards [tube] with s h
  rw [dist_eq_norm]
  have H:‖A s-A b‖≤ε/2:=
    (ContinuousMap.norm_le _ hε.le).mpr (fun t=>(h t).le)
  exact H.trans_lt (half_lt_self ep)

#print axioms joint_compact_profile_norm_continuity
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

