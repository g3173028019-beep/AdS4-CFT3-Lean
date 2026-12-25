import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachChart
import Mathlib.Analysis.Calculus.DSlope
/-!
# Banach-holomorphic Darboux partner and exact removal of its zero path

The actual axial-to-polar intertwiner is a polynomial operator
on the continuous radial pair, with continuous coefficient maps
on the closed physical interval. Its Banach-valued holomorphic
partner vanishes as a full radial path at the special point,
not just in its two UV readouts. Divided differences consequently
define an actual uniform normalized family on the whole radius.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def banachW (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):FullRadial:=
  ⟨fun u=>W a K c u,continuousOn_iff_continuous_restrict.mp (by
    intro u U
    have H:=denom_positive ha.le hot.le K0 Rt U
    exact (W_deriv (a:=a) (H.1.trans_le H.2).ne').continuousAt.continuousWithinAt)⟩

def banachF (a:ℝ):FullRadial:=
  ⟨fun u=>(f a u:ℂ),by unfold f;fun_prop⟩

def banachSpV (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):FullRadial:=
  ⟨fun u=>(Sp a K c u:ℂ)-(V a K c u:ℂ),continuousOn_iff_continuous_restrict.mp (by
    intro u U
    have H:=denom_positive ha.le hot.le K0 Rt U
    exact ((Sp_deriv (a:=a) (H.1.trans_le H.2).ne').ofReal_comp.continuousAt.sub
      (axial_potential_deriv a K c u).ofReal_comp.continuousAt).continuousWithinAt)⟩

def banachConst (s:ℂ):FullRadial:=ContinuousMap.const _ s
lemma banach_const_analytic (s:ℂ):AnalyticAt ℂ banachConst s:=by
  change AnalyticAt ℂ (⇑(ContinuousLinearMap.const ℂ (Icc (0:ℝ) 1):ℂ→L[ℂ]FullRadial)) s
  exact (show ℂ→L[ℂ]FullRadial from ContinuousLinearMap.const ℂ (Icc (0:ℝ) 1)).analyticAt s

namespace CrossingChart
variable {a K c:ℝ} {ha:0<a} {hot:a<3} {K0:0<K} {Rt:rootEq a K c}

def banachPolarY (A:CrossingChart a ha.le hot) (K0:0<K) (Rt:rootEq a K c) (s:ℂ):FullRadial:=
  (banachW a K c ha hot K0 Rt+banachConst s)*A.banachY K c s-
    banachF a*A.banachD K c s
def banachPolarD (A:CrossingChart a ha.le hot) (K0:0<K) (Rt:rootEq a K c) (s:ℂ):FullRadial:=
  (banachW a K c ha hot K0 Rt-banachConst s)*A.banachD K c s+
    banachSpV a K c ha hot K0 Rt*A.banachY K c s

theorem banach_polar_analytic (A:CrossingChart a ha.le hot) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (P:s∈A.incomingDomain K c):
    AnalyticAt ℂ (A.banachPolarY (ha:=ha) K0 Rt) s∧AnalyticAt ℂ (A.banachPolarD (ha:=ha) K0 Rt) s:=by
  obtain ⟨Y,D⟩:=A.banach_analytic P
  have T:=banach_const_analytic s
  exact ⟨((analyticAt_const.add T).mul Y).sub (analyticAt_const.mul D),
    ((analyticAt_const.sub T).mul D).add (analyticAt_const.mul Y)⟩

theorem banach_polar_values (A:CrossingChart a ha.le hot) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (P:s∈A.incomingDomain K c) (u:Icc (0:ℝ) 1):
    A.banachPolarY (ha:=ha) K0 Rt s u=chartPolarY A K c s u∧
      A.banachPolarD (ha:=ha) K0 Rt s u=chartPolarD A K c s u:=by
  obtain ⟨Y,D⟩:=A.banach_values P u
  constructor
  · change (W a K c u+s)*A.banachY K c s u-(f a u:ℂ)*A.banachD K c s u=_
    rw [Y,D]
    rfl
  · change (W a K c u-s)*A.banachD K c s u+
      ((Sp a K c u:ℂ)-(V a K c u:ℂ))*A.banachY K c s u=_
    rw [Y,D]
    rfl

end CrossingChart

theorem incoming_special_partner_zero {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s:=-(b K c:ℂ)
    EqOn (partnerY a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s))
      (fun _=>0) (Icc 0 1) ∧
    EqOn (partnerD a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s))
      (fun _=>0) (Icc 0 1):=by
  let s:=-(b K c:ℂ)
  obtain ⟨Y,D⟩:=incoming_global_special_exact ha hot K0 Rt S
  let y:=partnerY a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
  let d:=partnerD a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
  have E:EqOn y (fun _=>0) (Icc 0 1):=by
    intro u U
    unfold y partnerY
    rw [Y U,D U]
    have H:=denom_positive ha.le hot.le K0 Rt U
    have N:(denom K c u:ℂ)≠0:=ofReal_ne_zero.mpr (H.1.trans_le H.2).ne'
    have M:((K:ℂ)+(c:ℂ))≠0:=by exact_mod_cast (denom_gap ha.le hot.le K0 Rt).ne'
    unfold W Polar.S specialGlobalY specialGlobalD s
    push_cast
    field_simp [N,M]
    unfold denom
    push_cast
    ring
  have R:Regular a K c s y d:=(actual_incoming_global_polar ha hot K0 Rt S).1
  have E':EqOn d (fun _=>0) (Ioo 0 1):=by
    intro u U
    have P:HasDerivAt y (d u) u:=(R.equation u U).choose_spec.1
    have Q:HasDerivAt y 0 u:=by
      apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds U] with x X
      exact E (Ioo_subset_Icc_self X)
    exact P.unique Q
  exact ⟨E,incoming_closed_eq R.slopeC continuousOn_const E'⟩

theorem incoming_special_banach_zero {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s:=-(b K c:ℂ)
    let A:=frequencyChart a K c ha.le hot s
    A.banachPolarY (ha:=ha) K0 Rt s=0∧A.banachPolarD (ha:=ha) K0 Rt s=0:=by
  let s:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  obtain ⟨Y,D⟩:=incoming_special_partner_zero ha hot K0 Rt S
  constructor
  · ext u
    exact (A.banach_polar_values (ha:=ha) K0 Rt P u).1.trans (Y u.2)
  · ext u
    exact (A.banach_polar_values (ha:=ha) K0 Rt P u).2.trans (D u.2)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
