import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipAnalytic
import AdS4CFT3.HydroElectricRNFiniteKHotDarbouxGreenIdentity
/-!
# Fixed arbitrary nonzero momentum true polar crossing chart
For any physical charged nonextremal background, K>0 and
either root c, choose the genuine local analytic horizon
unit chart centered at (K,c,0), not the hydrodynamic K=0
chart. Its linear Darboux partner solves the actual polar
equation and gives its true UV value and Robin source.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotDarboux Polar

def fixedKChart (a K c:ℝ) (ha:0≤a) (hot:a<3):CrossingChart a ha hot:=
  CrossingChart.standard ha hot K c
def fixedKDomain (a K c:ℝ) (ha:0≤a) (hot:a<3):Set ℂ:=
  {s|(K,c,s)∈(fixedKChart a K c ha hot).domain}

lemma fixed_K_domain_mem_nhds {a K c:ℝ} (ha:0≤a) (hot:a<3):
    fixedKDomain a K c ha hot∈𝓝 (0:ℂ):=by
  let A:=fixedKChart a K c ha hot
  have C:Continuous (fun s:ℂ=>(K,c,s)):=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have T:Tendsto (fun s:ℂ=>(K,c,s)) (𝓝 0) (𝓝 (K,c,(0:ℂ))):=C.continuousAt.tendsto
  have B:A.domain∈𝓝 (K,c,(0:ℂ)):=A.domain_mem_nhds
  exact T.eventually B

def fixedPolarY (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℝ→ℂ:=
  let A:=fixedKChart a K c ha hot
  partnerY a K c s (A.Y (K,c,s)) (A.D (K,c,s))
def fixedPolarD (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℝ→ℂ:=
  let A:=fixedKChart a K c ha hot
  partnerD a K c s (A.Y (K,c,s)) (A.D (K,c,s))
def fixedPolarSource (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  let A:=fixedKChart a K c ha hot
  (b K c:ℂ)*A.canon (K,c,s)-((K:ℂ)/2+s^2)*A.source (K,c,s)
def fixedPolarValue (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  let A:=fixedKChart a K c ha hot
  ((b K c:ℂ)+(c/K:ℝ))*A.source (K,c,s)-A.canon (K,c,s)
def fixedPolarResponse (a K c:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -fixedPolarValue a K c ha hot s/fixedPolarSource a K c ha hot s

theorem actual_fixed_K_polar_partner {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (P:s∈fixedKDomain a K c ha.le hot):
    let Y:=fixedPolarY a K c ha.le hot s
    let D:=fixedPolarD a K c ha.le hot s
    Regular a K c s Y D∧Y 1=(b K c:ℂ)+s∧Y 0=fixedPolarValue a K c ha.le hot s∧
      robin K c s Y D=fixedPolarSource a K c ha.le hot s:=by
  dsimp only
  let A:=fixedKChart a K c ha.le hot
  let p:FrobParameter:=(K,c,s)
  let y:=A.Y p
  let d:=A.D p
  obtain ⟨R,H,U,C⟩:=A.actual_regular P
  have B:Regular a K c s (fixedPolarY a K c ha.le hot s) (fixedPolarD a K c ha.le hot s):=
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
    unfold fixedPolarValue
    change _=((b K c:ℂ)+(c/K:ℝ))*A.source p-A.canon p
    ring
  · change robin K c s (partnerY a K c s y d) (partnerD a K c s y d)=_
    have U':y 0=A.source p:=U
    rw [N.2,D0,U']
    unfold fixedPolarSource
    change _=(b K c:ℂ)*A.canon p-((K:ℂ)/2+s^2)*A.source p
    linear_combination (norm:=ring) -A.source p*L

theorem fixed_polar_analytic_coefficients {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:s∈fixedKDomain a K c ha hot):
    AnalyticAt ℂ (fixedPolarSource a K c ha hot) s∧
    AnalyticAt ℂ (fixedPolarValue a K c ha hot) s:=by
  let A:=fixedKChart a K c ha hot
  have U:=A.source_frequency_analytic P
  have C:=A.canon_frequency_analytic P
  exact ⟨(analyticAt_const.mul C).sub ((analyticAt_const.add (analyticAt_id.pow 2)).mul U),
    (analyticAt_const.mul U).sub C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
