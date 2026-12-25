import AdS4CFT3.HydroElectricRNFiniteKHotDynamicDarboux
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
import AdS4CFT3.HydroElectricRNFiniteKPolarAnalyticResponse
/-!
# Actual hot Robin–Dirichlet Green identity at arbitrary causal s

The hot polar physical Robin response convention includes
a minus sign relative to the unit Robin field. The product
Green identity retains this sign and remains valid even if
the partner source vanishes at an algebraically special
frequency. It is an actual solution identity rather than
a formal potential intertwining.
-/
noncomputable section
set_option maxHeartbeats 300000
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
open Polar

def partnerNum (K c:ℝ) (G:ℂ):ℂ:=(b K c:ℂ)+(c/K:ℝ)-G
def partnerDen (K c:ℝ) (s G:ℂ):ℂ:=
  (b K c:ℂ)*(G-(c/K:ℝ))-s^2

lemma partnerDen_reduced {a K c:ℝ} (ha:0<a) (K0:0<K) (rt:rootEq a K c) (s G:ℂ):
    partnerDen K c s G=(b K c:ℂ)*G-(K:ℂ)/2-s^2:=by
  have q:(b K c:ℂ)*((c/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 rt)]
  unfold partnerDen
  linear_combination (norm:=ring) -q

theorem actual_hot_Darboux_identity {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S0:s∈closedRight):
    let G:=FiniteKStability.greenCurve a K c ha.le hot s
    partnerDen K c s G*Polar.response ha.le hot K0 rt S0= -partnerNum K c G:=by
  let Y:=unitField (K:=K) (c:=c) ha.le hot S0
  let D:=unitSlope (K:=K) (c:=c) ha.le hot S0
  let G:=FiniteKStability.greenCurve a K c ha.le hot s
  obtain ⟨A,Y0,_⟩:=FiniteKStability.unit_spec ha.le hot K0 rt S0
  change Y 0=1 at Y0
  have E:G=canonical s Y D:=actual_green ha.le hot K0 rt S0
  have d0:D 0=G+s:=by
    unfold canonical at E
    rw [Y0,mul_one] at E
    exact eq_add_of_sub_eq E.symm
  let U:=partnerY a K c s Y D
  let Q:=partnerD a K c s Y D
  have B:Regular a K c s U Q:=actual_hot_dynamic_partner ha hot K0 rt A
  obtain ⟨N,T⟩:=actual_partner_UV ha K0 rt s Y D
  have n:U 0=partnerNum K c G:=by
    change partnerY a K c s Y D 0=_
    rw [N,Y0,d0]
    unfold partnerNum
    ring
  have d:robin K c s U Q=partnerDen K c s G:=by
    change robin K c s (partnerY a K c s Y D) (partnerD a K c s Y D)=_
    rw [T,Y0,d0]
    unfold partnerDen
    ring
  have R:=Polar.response_actual ha.le hot K0 rt S0 B
  rw [n,d] at R
  exact R.symm

theorem actual_hot_Darboux_curve_identity (F:Polar.Family) (ha:0<F.a)
    {s:ℂ} (S0:s∈closedRight):
    let G:=FiniteKStability.greenCurve F.a F.K F.c F.ha F.hot s
    partnerDen F.K F.c s G*F.greenCurve s= -partnerNum F.K F.c G:=by
  rw [F.actual_green S0]
  exact actual_hot_Darboux_identity ha F.hot F.K0 F.rt S0

theorem actual_hot_partner_den_zero_only_special {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S0:s∈closedRight)
    (D:partnerDen K c s (FiniteKStability.greenCurve a K c ha.le hot s)=0):
    s=(b K c:ℂ)∨s=-(b K c:ℂ):=by
  let G:=FiniteKStability.greenCurve a K c ha.le hot s
  have h:partnerDen K c s G*Polar.response ha.le hot K0 rt S0= -partnerNum K c G:=
    actual_hot_Darboux_identity ha hot K0 rt S0
  change partnerDen K c s G=0 at D
  rw [D,zero_mul] at h
  have N:partnerNum K c G=0:=neg_eq_zero.mp h.symm
  unfold partnerNum at N
  unfold partnerDen at D
  have E:s^2=(b K c:ℂ)^2:=by linear_combination (norm:=ring) -D-(b K c:ℂ)*N
  have F:(s-(b K c:ℂ))*(s+(b K c:ℂ))=0:=by linear_combination (norm:=ring) E
  exact (mul_eq_zero.mp F).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotDarboux
