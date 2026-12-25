import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripGlobal
import Mathlib.Analysis.Meromorphic.Order
/-!
# Globally meromorphic physical hot RN polar response

The true Robin source is holomorphic on the connected half-strip
and nonzero on the whole Fourier axis. Its zeros are therefore
discrete, each of finite positive analytic multiplicity. The
actual polar response is meromorphic throughout this region.
It is not asserted that all zeros are simple or that all are
physical poles at the exceptional degenerate Darboux frequency.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

theorem incoming_global_polar_meromorphic {a K c:ℝ} (ha:0≤a) (hot:a<3):
    MeromorphicOn (incomingGlobalPolarResponse a K c ha hot) (incomingOpenHalfStrip a):=by
  obtain ⟨U,V⟩:=incoming_global_polar_analytic (K:=K) (c:=c) ha hot
  exact fun s S=>(V s S).neg.meromorphicAt.div (U s S).meromorphicAt

theorem incoming_global_source_isolated {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    ∀ᶠ z in 𝓝[≠] s,incomingGlobalPolarSource a K c ha.le hot z≠0:=by
  let U:=incomingGlobalPolarSource a K c ha.le hot
  have F:AnalyticOnNhd ℂ U (incomingOpenHalfStrip a):=
    (incoming_global_polar_analytic (K:=K) (c:=c) ha.le hot).1
  rcases (F s S).eventually_eq_zero_or_eventually_ne_zero with E|E
  · have C:IsPreconnected (incomingOpenHalfStrip a):=
      (convex_halfSpace_re_gt (-hotKappa a/4)).isPreconnected
    have Z:=F.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const C S E
    have N:U 0≠0:=(incoming_global_polar_axis ha hot K0 Rt (s:=(0:ℂ)) (by norm_num)).1
    exact False.elim (N (Z (incomingOpenHalfStrip_zero hot)))
  · exact E

theorem incoming_global_root_finite_order {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (Z:incomingGlobalPolarSource a K c ha.le hot s=0):
    ∃n:ℕ,0<n∧meromorphicOrderAt (incomingGlobalPolarSource a K c ha.le hot) s=(n:ℤ):=by
  let U:=incomingGlobalPolarSource a K c ha.le hot
  have A:AnalyticAt ℂ U s:=(incoming_global_polar_analytic (K:=K) (c:=c) ha.le hot).1 s S
  have N:meromorphicOrderAt U s≠⊤:=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero A.meromorphicAt).2
    (incoming_global_source_isolated ha hot K0 Rt S)
  have Q:analyticOrderAt U s≠0:=A.analyticOrderAt_ne_zero.mpr Z
  have T:analyticOrderAt U s≠⊤:=by
    intro H
    apply N
    rw [A.meromorphicOrderAt_eq,H,ENat.map_top]
  obtain ⟨n,E⟩:=ENat.ne_top_iff_exists.mp T
  have P:n≠0:=by intro W;subst n;exact Q E.symm
  exact ⟨n,Nat.pos_of_ne_zero P,by rw [A.meromorphicOrderAt_eq,←E,ENat.map_natCast]⟩

/-- If the actual boundary value is nonzero at a source zero, there
is a genuine pole of exactly the source multiplicity. -/
theorem incoming_global_pole_order {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (Z:incomingGlobalPolarSource a K c ha.le hot s=0)
    (N:incomingGlobalPolarValue a K c ha.le hot s≠0):
    ∃n:ℕ,0<n∧meromorphicOrderAt (incomingGlobalPolarResponse a K c ha.le hot) s= -(n:ℤ):=by
  obtain ⟨n,np,E⟩:=incoming_global_root_finite_order ha hot K0 Rt S Z
  obtain ⟨U,V⟩:=incoming_global_polar_analytic (K:=K) (c:=c) ha.le hot
  have Ua:=U s S
  have Va:=V s S
  have V0:meromorphicOrderAt (incomingGlobalPolarValue a K c ha.le hot) s=0:=by
    rw [Va.meromorphicOrderAt_eq,Va.analyticOrderAt_eq_zero.mpr N]
    rfl
  refine ⟨n,np,?_⟩
  unfold incomingGlobalPolarResponse
  change meromorphicOrderAt ((-incomingGlobalPolarValue a K c ha.le hot)/
    incomingGlobalPolarSource a K c ha.le hot) s=_
  rw [meromorphicOrderAt_div Va.neg.meromorphicAt Ua.meromorphicAt,←meromorphicOrderAt_neg,V0,E]
  simp

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
