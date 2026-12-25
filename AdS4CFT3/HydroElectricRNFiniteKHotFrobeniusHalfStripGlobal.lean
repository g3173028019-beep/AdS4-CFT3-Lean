import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripOverlap
/-!
# Global half-strip physical analytic source and canonical slope

Choose the local Volterra chart centered at the evaluation
frequency. Radial IVP uniqueness proves equality with any chart
whose neighborhood contains that frequency. Thus the pointwise
chart choice has a globally analytic readout, independent of the
damping used in its local construction.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def incomingGlobalY (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℝ→ℂ :=
  (frequencyChart a K c ha hot s).Y (K,c,s)
def incomingGlobalD (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℝ→ℂ :=
  (frequencyChart a K c ha hot s).D (K,c,s)
def incomingGlobalU (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ :=
  (frequencyChart a K c ha hot s).source (K,c,s)
def incomingGlobalC (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ :=
  (frequencyChart a K c ha hot s).canon (K,c,s)

theorem incoming_global_regular {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    let Y:=incomingGlobalY a K c ha hot s
    let D:=incomingGlobalD a K c ha hot s
    RegularEF a K c s Y D∧Y 1=1∧Y 0=incomingGlobalU a K c ha hot s∧
      canonical s Y D=incomingGlobalC a K c ha hot s :=
  (frequencyChart a K c ha hot s).incoming_regular (incoming_frequency_chart_center ha hot S)

theorem incoming_global_local_readouts {a K c:ℝ} (ha:0≤a) (hot:a<3)
    (A:CrossingChart a ha hot) {s:ℂ} (P:s∈A.incomingDomain K c):
    incomingGlobalU a K c ha hot s=A.source (K,c,s) ∧
      incomingGlobalC a K c ha hot s=A.canon (K,c,s) :=
  incoming_readouts_overlap (frequencyChart a K c ha hot s) A
    (incoming_frequency_chart_center ha hot P.2.1) P

theorem incoming_global_readouts_analytic {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (S:s∈incomingOpenHalfStrip a):
    AnalyticAt ℂ (incomingGlobalU a K c ha hot) s ∧
      AnalyticAt ℂ (incomingGlobalC a K c ha hot) s := by
  let A:=frequencyChart a K c ha hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha hot S
  obtain ⟨U,C⟩:=A.incoming_readouts_analytic P
  have N:A.incomingDomain K c∈𝓝 s:=incoming_frequency_neighborhood ha hot S
  constructor
  · apply U.congr
    filter_upwards [N] with z Z
    exact (incoming_global_local_readouts ha hot A Z).1.symm
  · apply C.congr
    filter_upwards [N] with z Z
    exact (incoming_global_local_readouts ha hot A Z).2.symm

def incomingGlobalPolarSource (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ :=
  (b K c:ℂ)*incomingGlobalC a K c ha hot s-((K:ℂ)/2+s^2)*incomingGlobalU a K c ha hot s
def incomingGlobalPolarValue (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ :=
  ((b K c:ℂ)+(c/K:ℝ))*incomingGlobalU a K c ha hot s-incomingGlobalC a K c ha hot s
def incomingGlobalPolarResponse (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ :=
  -incomingGlobalPolarValue a K c ha hot s/incomingGlobalPolarSource a K c ha hot s

theorem incoming_global_polar_analytic {a K c:ℝ} (ha:0≤a) (hot:a<3):
    AnalyticOnNhd ℂ (incomingGlobalPolarSource a K c ha hot) (incomingOpenHalfStrip a)∧
      AnalyticOnNhd ℂ (incomingGlobalPolarValue a K c ha hot) (incomingOpenHalfStrip a):=by
  have R:=fun s S=>incoming_global_readouts_analytic (K:=K) (c:=c) ha hot (s:=s) S
  exact ⟨fun s S=>(analyticAt_const.mul (R s S).2).sub
    ((analyticAt_const.add (analyticAt_id.pow 2)).mul (R s S).1),
    fun s S=>(analyticAt_const.mul (R s S).1).sub (R s S).2⟩

theorem actual_incoming_global_polar {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    let Y:=partnerY a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
    let D:=partnerD a K c s (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s)
    Regular a K c s Y D∧Y 1=(b K c:ℂ)+s∧Y 0=incomingGlobalPolarValue a K c ha.le hot s∧
      robin K c s Y D=incomingGlobalPolarSource a K c ha.le hot s :=
  actual_incoming_polar_partner ha hot K0 Rt (frequencyChart a K c ha.le hot s)
    (incoming_frequency_chart_center ha.le hot S)

theorem incoming_global_polar_causal {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈closedRight) (N:(b K c:ℂ)+s≠0):
    incomingGlobalPolarSource a K c ha.le hot s≠0 ∧
      incomingGlobalPolarResponse a K c ha.le hot s=Polar.response ha.le hot K0 Rt S := by
  have G:s∈incomingOpenHalfStrip a:=by
    change -hotKappa a/4<s.re
    have P:=frob_kappa_pos hot
    have Q:0≤s.re:=S
    linarith
  let A:=frequencyChart a K c ha.le hot s
  have P:s∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot G
  have R:=incoming_polar_causal_source_nonzero ha hot K0 Rt A P S N
  exact ⟨R,actual_incoming_causal_response ha hot K0 Rt A P S R⟩

theorem incoming_global_polar_axis {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s.re=0):
    incomingGlobalPolarSource a K c ha.le hot s≠0 ∧
      AnalyticAt ℂ (incomingGlobalPolarResponse a K c ha.le hot) s := by
  have P:=incoming_global_polar_causal ha hot K0 Rt (show s∈closedRight from S.ge)
    (physical_b_add_axis_ne ha K0 Rt S)
  have G:s∈incomingOpenHalfStrip a:=by
    change -hotKappa a/4<s.re
    rw [S]
    have T:=frob_kappa_pos hot
    linarith
  obtain ⟨U,V⟩:=incoming_global_polar_analytic (K:=K) (c:=c) ha.le hot
  exact ⟨P.1,(V s G).neg.div (U s G) P.1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
