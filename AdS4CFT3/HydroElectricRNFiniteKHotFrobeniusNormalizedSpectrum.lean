import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedPhysical
import Mathlib.Analysis.Meromorphic.Order
/-!
# Physical scalar spectrum after removal of the common Darboux factor
The normalized source is the exact source of a regular field
with unit future-horizon amplitude everywhere on the half-strip.
The causal no-mode theorem therefore applies without any
exceptional-frequency condition. At a source zero the normal
value cannot vanish (ordinary UV Cauchy uniqueness), so it is
a genuine finite-order physical pole, not an artificial zero.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

theorem normalized_polar_causal {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈closedRight):
    normalizedPolarSource a K c ha.le hot s≠0∧
      normalizedPolarResponse a K c ha.le hot s=Polar.response ha.le hot K0 Rt S:=by
  have G:s∈incomingOpenHalfStrip a:=by
    change -hotKappa a/4 < s.re
    have H:=frob_kappa_pos hot
    have Q:0 ≤ s.re:=S
    linarith
  obtain ⟨R,H,V,U⟩:=actual_normalized_global_polar ha hot K0 Rt G
  have N:normalizedPolarSource a K c ha.le hot s≠0:=by
    intro Z
    have E:=closed_causal_no_robin_mode ha.le hot K0 Rt S R (U.trans Z)
    have T:Tendsto (normalizedGlobalY a K c ha hot K0 Rt s) (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u X
      exact (E u X).symm
    exact one_ne_zero (H.symm.trans (tendsto_nhds_unique (end_right R.fieldC) T))
  refine ⟨N,?_⟩
  have E:=Polar.response_actual ha.le hot K0 Rt S R
  rw [V,U] at E
  unfold normalizedPolarResponse
  exact (div_eq_iff N).mpr (by rw [mul_comm];exact E)

theorem normalized_polar_meromorphic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):
    MeromorphicOn (normalizedPolarResponse a K c ha.le hot) (incomingOpenHalfStrip a):=by
  obtain ⟨U,V⟩:=normalized_polar_analytic ha hot K0 Rt
  exact fun s S=>(V s S).neg.meromorphicAt.div (U s S).meromorphicAt

theorem normalized_source_isolated {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    ∀ᶠ z in 𝓝[≠] s,normalizedPolarSource a K c ha.le hot z≠0:=by
  let U:=normalizedPolarSource a K c ha.le hot
  have A:AnalyticOnNhd ℂ U (incomingOpenHalfStrip a):=(normalized_polar_analytic ha hot K0 Rt).1
  rcases (A s S).eventually_eq_zero_or_eventually_ne_zero with E|E
  · have C:IsPreconnected (incomingOpenHalfStrip a):=(convex_halfSpace_re_gt (-hotKappa a/4)).isPreconnected
    have N:=A.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const C S E
    have H:U 0≠0:=(normalized_polar_causal ha hot K0 Rt (s:=(0:ℂ)) (by norm_num [closedRight])).1
    exact False.elim (H (N (incomingOpenHalfStrip_zero hot)))
  · exact E

theorem normalized_value_at_root {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a) (Z:normalizedPolarSource a K c ha.le hot s=0):
    normalizedPolarValue a K c ha.le hot s≠0:=by
  obtain ⟨R,H,V,U⟩:=actual_normalized_global_polar ha hot K0 Rt S
  intro E
  have Y0:=V.trans E
  have D0:=U.trans Z
  unfold robin at D0
  rw [Y0,mul_zero,add_zero] at D0
  exact one_ne_zero (H.symm.trans (polar_ordinary_UV_zero ha.le hot K0 Rt R Y0 D0 1 (by norm_num)))

theorem normalized_root_pole {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a) (Z:normalizedPolarSource a K c ha.le hot s=0):
    s.re<0∧∃n:ℕ,0<n∧meromorphicOrderAt (normalizedPolarResponse a K c ha.le hot) s= -(n:ℤ):=by
  have N:=normalized_value_at_root ha hot K0 Rt S Z
  obtain ⟨U,V⟩:=normalized_polar_analytic ha hot K0 Rt
  let A:=normalizedPolarSource a K c ha.le hot
  let B:=normalizedPolarValue a K c ha.le hot
  have Ua:AnalyticAt ℂ A s:=U s S
  have Va:AnalyticAt ℂ B s:=V s S
  have M:meromorphicOrderAt A s≠⊤:=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero Ua.meromorphicAt).2
      (normalized_source_isolated ha hot K0 Rt S)
  have T:analyticOrderAt A s≠⊤:=by
    intro E
    apply M
    rw [Ua.meromorphicOrderAt_eq,E,ENat.map_top]
  obtain ⟨n,E⟩:=ENat.ne_top_iff_exists.mp T
  have P:n≠0:=by intro H;subst n;exact (Ua.analyticOrderAt_ne_zero.mpr Z) E.symm
  have A0:meromorphicOrderAt A s=(n:ℤ):=by rw [Ua.meromorphicOrderAt_eq,←E,ENat.map_natCast]
  have B0:meromorphicOrderAt B s=0:=by rw [Va.meromorphicOrderAt_eq,Va.analyticOrderAt_eq_zero.mpr N];rfl
  refine ⟨?_,n,Nat.pos_of_ne_zero P,?_⟩
  · by_contra! H
    exact (normalized_polar_causal ha hot K0 Rt (show s∈closedRight from H)).1 Z
  · change meromorphicOrderAt (-B/A) s=_
    rw [meromorphicOrderAt_div Va.neg.meromorphicAt Ua.meromorphicAt,←meromorphicOrderAt_neg,B0,A0]
    simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
