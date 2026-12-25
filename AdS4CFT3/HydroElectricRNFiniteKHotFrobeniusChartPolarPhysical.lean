import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFrequencyChart
import AdS4CFT3.HydroElectricRNFiniteKHotDynamicDarboux
import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
/-!
# Actual polar partner on any genuine analytic radial chart
The normalized physical EF axial trajectory at (K,c,s)
maps to the exact regular true polar field, with horizon
b+s, its genuine Robin source and its genuine boundary
value. The two scalar readouts are analytic in frequency.
This now applies to the newly centered nonstatic chart.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux Polar

def chartPolarY {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):ℝ→ℂ:=
  partnerY a K c s (A.Y (K,c,s)) (A.D (K,c,s))
def chartPolarD {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):ℝ→ℂ:=
  partnerD a K c s (A.Y (K,c,s)) (A.D (K,c,s))
def chartPolarSource {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):ℂ:=
  (b K c:ℂ)*A.canon (K,c,s)-((K:ℂ)/2+s^2)*A.source (K,c,s)
def chartPolarValue {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):ℂ:=
  ((b K c:ℂ)+(c/K:ℝ))*A.source (K,c,s)-A.canon (K,c,s)
def chartPolarResponse {a:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) (K c:ℝ) (s:ℂ):ℂ:=
  -chartPolarValue A K c s/chartPolarSource A K c s

theorem actual_chart_polar_partner {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) (A:CrossingChart a ha.le hot) {s:ℂ} (P:(K,c,s)∈A.domain):
    let Y:=chartPolarY A K c s
    let D:=chartPolarD A K c s
    Regular a K c s Y D∧Y 1=(b K c:ℂ)+s∧Y 0=chartPolarValue A K c s∧
      robin K c s Y D=chartPolarSource A K c s:=by
  dsimp only
  let p:FrobParameter:=(K,c,s)
  let y:=A.Y p
  let d:=A.D p
  obtain ⟨R,H,U,C⟩:=A.actual_regular P
  have B:Regular a K c s (chartPolarY A K c s) (chartPolarD A K c s):=
    actual_hot_dynamic_partner ha hot K0 Rt R
  have D0:d 0=A.canon p+s*y 0:=by
    have E:canonical s y d=A.canon p:=C
    unfold canonical at E
    exact eq_add_of_sub_eq E
  have L:(b K c:ℂ)*((c/K:ℝ):ℂ)=(K:ℂ)/2:=by
    unfold b
    push_cast
    field_simp [ofReal_ne_zero.mpr K0.ne',ofReal_ne_zero.mpr (root_nonzero ha K0 Rt)]
  have N:=actual_partner_UV ha K0 Rt s y d
  refine ⟨B,?_,?_,?_⟩
  · change partnerY a K c s y d 1=_
    have e:y 1=1:=H
    unfold partnerY W Polar.S
    rw [e]
    simp [f]
  · change partnerY a K c s y d 0=_
    have U':y 0=A.source p:=U
    rw [N.1,D0,U']
    unfold chartPolarValue
    change _=((b K c:ℂ)+(c/K:ℝ))*A.source p-A.canon p
    ring
  · change robin K c s (partnerY a K c s y d) (partnerD a K c s y d)=_
    have U':y 0=A.source p:=U
    rw [N.2,D0,U']
    unfold chartPolarSource
    change _=(b K c:ℂ)*A.canon p-((K:ℂ)/2+s^2)*A.source p
    linear_combination (norm:=ring) -A.source p*L

theorem chart_polar_analytic_coefficients {a K c:ℝ} {ha:0≤a} {hot:a<3}
    (A:CrossingChart a ha hot) {s:ℂ} (P:(K,c,s)∈A.domain):
    AnalyticAt ℂ (chartPolarSource A K c) s∧AnalyticAt ℂ (chartPolarValue A K c) s:=by
  have U:=A.source_frequency_analytic P
  have C:=A.canon_frequency_analytic P
  exact ⟨(analyticAt_const.mul C).sub ((analyticAt_const.add (analyticAt_id.pow 2)).mul U),
    (analyticAt_const.mul U).sub C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
