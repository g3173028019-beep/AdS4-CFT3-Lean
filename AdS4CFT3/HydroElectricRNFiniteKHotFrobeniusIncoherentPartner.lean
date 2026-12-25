import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonJet
import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
import AdS4CFT3.HydroElectricRNFiniteKHotIncoherentScaledPartnerIdentity
/-!
# True continued negative-root polar Robin partner
The nonzero-source photon master is normalized to unit
source in the entire crossing chart. Its actual regular
Darboux partner has the exact known Robin source and
boundary value for all complex frequencies. This permits
a physical polar source-zero problem on the damped side,
without a postulated analytically continued denominator.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux HotShearHydro HotPhotonHydro Polar

def incoherentRobinSource (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  (b K (rootM a K):ℂ)*photonContinuedG a K ha hot s-(K:ℂ)/2-s^2

def incoherentRobinValue (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  (b K (rootM a K):ℂ)+(rootM a K/K:ℝ)-photonContinuedG a K ha hot s

def incoherentContinuedPolar (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -incoherentRobinValue a K ha hot s/incoherentRobinSource a K ha hot s

theorem actual_incoherent_continued_partner {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:photonContinuedP a K s∈photonJointDomain a ha.le hot):
    ∃Y D:ℝ→ℂ,Polar.Regular a K (rootM a K) s Y D∧
      Y 0=incoherentRobinValue a K ha.le hot s∧
      robin K (rootM a K) s Y D=incoherentRobinSource a K ha.le hot s:=by
  let p:=photonContinuedP a K s
  let Y:=photonJointY a ha.le hot p
  let D:=photonJointD a ha.le hot p
  have A:=actual_photon_joint_regular ha.le hot P
  have R:rootEq a K (rootM a K):=(roots ha.le K0.le).2
  have B:=actual_hot_dynamic_partner ha hot K0 R A.1
  have N:=actual_partner_UV ha K0 R s Y D
  have U:Y 0=1:=A.2.1
  have C:canonical s Y D=photonContinuedG a K ha.le hot s:=A.2.2
  have D0:D 0=photonContinuedG a K ha.le hot s+s:=by
    unfold canonical at C
    rw [U,mul_one] at C
    exact eq_add_of_sub_eq C
  have L:(b K (rootM a K):ℂ)*((rootM a K/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 R)]
  refine ⟨partnerY a K (rootM a K) s Y D,partnerD a K (rootM a K) s Y D,B,?_,?_⟩
  · rw [N.1,D0,U]
    unfold incoherentRobinValue
    ring
  · rw [N.2,D0,U]
    unfold incoherentRobinSource
    linear_combination (norm:=ring) -L

theorem actual_incoherent_continued_causal {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:photonContinuedP a K s∈photonJointDomain a ha.le hot) (S:s∈closedRight)
    (N:incoherentRobinSource a K ha.le hot s≠0):
    incoherentContinuedPolar a K ha.le hot s=Polar.response ha.le hot K0 (roots ha.le K0.le).2 S:=by
  obtain ⟨Y,D,B,V,U⟩:=actual_incoherent_continued_partner ha hot K0 P
  have E:=Polar.response_actual ha.le hot K0 (roots ha.le K0.le).2 S B
  rw [V,U] at E
  unfold incoherentContinuedPolar
  apply (div_eq_iff N).mpr
  rw [mul_comm]
  exact E

theorem incoherent_robin_analytic {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:photonContinuedP a K s∈photonJointDomain a ha hot):
    AnalyticAt ℂ (incoherentRobinSource a K ha hot) s∧
      AnalyticAt ℂ (incoherentRobinValue a K ha hot) s:=by
  have G:AnalyticAt ℂ (photonContinuedG a K ha hot) s:=photon_joint_green_analytic ha hot P
  constructor
  · exact ((analyticAt_const.mul G).sub analyticAt_const).sub (analyticAt_id.pow 2)
  · exact analyticAt_const.sub G

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
