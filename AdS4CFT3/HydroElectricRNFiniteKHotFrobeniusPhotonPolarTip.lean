import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPhotonChart
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarCanonicalFourth
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
/-!
# Genuine photon-normalized negative polar analytic horizon tip
The physical negative-root mode is the Darboux partner of
the joint photon chart divided by its actual nonzero UV
source. The normalization commutes with the linear Darboux
operator. Consequently its radial continuation has the same
analytic tip extension, scaled by the actual UV source.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux Polar

theorem actual_photon_normalized_polar_tip {a K:ℝ} (ha:0<a) (hot:a<3)
    (K0:0<K) {s:ℂ} (P:photonContinuedP a K s∈photonJointDomain a ha.le hot):
    let p:=photonContinuedP a K s
    let A:=photonChart a ha.le hot
    let g:=fun u=>(photonJointU a ha.le hot p)⁻¹*polarLocalTip a K (rootM a K) s u
    AnalyticAt ℝ g 1∧
    EqOn (partnerY a K (rootM a K) s (photonJointY a ha.le hot p) (photonJointD a ha.le hot p))
      g (Icc (1-A.r) 1):=by
  dsimp only
  let p:=photonContinuedP a K s
  let A:=photonChart a ha.le hot
  have Rt:rootEq a K (rootM a K):=(roots ha.le K0.le).2
  obtain ⟨C,E⟩:=actual_chart_polar_tip_extension A P.1 ha K0 Rt
  refine ⟨analyticAt_const.mul C,?_⟩
  intro u U
  calc
    _=(photonJointU a ha.le hot p)⁻¹*partnerY a K (rootM a K) s (A.Y p) (A.D p) u:=by
      change partnerY a K (rootM a K) s (fun x=>(photonJointU a ha.le hot p)⁻¹*A.Y p x)
        (fun x=>(photonJointU a ha.le hot p)⁻¹*A.D p x) u=_
      unfold partnerY
      ring
    _=_:=by
      have Q:partnerY a K (rootM a K) s (A.Y p) (A.D p) u=polarLocalTip a K (rootM a K) s u:=E U
      change (photonJointU a ha.le hot p)⁻¹*partnerY a K (rootM a K) s (A.Y p) (A.D p) u=
        (photonJointU a ha.le hot p)⁻¹*polarLocalTip a K (rootM a K) s u
      rw [Q]

theorem actual_photon_partner_fourth {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (P:photonContinuedP a K s∈photonJointDomain a ha.le hot):
    let p:=photonContinuedP a K s
    let Y:=partnerY a K (rootM a K) s (photonJointY a ha.le hot p) (photonJointD a ha.le hot p)
    let D:=partnerD a K (rootM a K) s (photonJointY a ha.le hot p) (photonJointD a ha.le hot p)
    RegularFourth a K (rootM a K) s Y D (filledAccel a K (rootM a K) s Y D)
      (masterThird a K (rootM a K) s Y D) (masterFourth a K (rootM a K) s Y D):=by
  dsimp only
  let A:=photonChart a ha.le hot
  have R:rootEq a K (rootM a K):=(roots ha.le K0.le).2
  have B:=actual_hot_dynamic_partner ha hot K0 R (actual_photon_joint_regular ha.le hot P).1
  obtain ⟨C,E⟩:=actual_photon_normalized_polar_tip ha hot K0 P
  exact actual_polar_fourth_from_analytic_tip ha.le hot K0 R P.1.1.1 B A.rpos A.rlt C E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
