import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCrossingChartMoments
import AdS4CFT3.HydroElectricRNFiniteKHotPhotonJointJet
/-!
# Genuinely continued unit-boundary photon branch at the optical threshold
Use the general crossing chart centered at (K,c,s)=(0,0,0).
The exact static master gives a nonzero UV source of the
unit-horizon field, so dividing by it yields a genuine
unit-source solution on the whole joint neighborhood.
Its base is exactly the known normalized X=1−γu, and
source-normalized field, moments and canonical response
are continuous, including small negative Re(s).
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro HotPhotonHydro HomogeneousStatic HomogeneousOptical

def photonChart (a:ℝ) (ha:0≤a) (hot:a<3):CrossingChart a ha hot:=
  CrossingChart.standard ha hot 0 0

def photonContinuedP (a K:ℝ) (s:ℂ):FrobParameter:=(K,rootM a K,s)

def photonJointU (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℂ:=(photonChart a ha hot).source p
def photonJointY (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter) (u:ℝ):ℂ:=
  (photonJointU a ha hot p)⁻¹*(photonChart a ha hot).Y p u
def photonJointD (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter) (u:ℝ):ℂ:=
  (photonJointU a ha hot p)⁻¹*(photonChart a ha hot).D p u
def photonJointG (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℂ:=
  (photonChart a ha hot).canon p/photonJointU a ha hot p

abbrev photonBase:FrobParameter:=(0,0,0)
def photonJointDomain (a:ℝ) (ha:0≤a) (hot:a<3):Set FrobParameter:=
  {p|p∈(photonChart a ha hot).domain∧photonJointU a ha hot p≠0}

theorem photon_base_source_nonzero {a:ℝ} (ha:0≤a) (hot:a<3):
    photonJointU a ha hot photonBase≠0:=by
  let A:=photonChart a ha hot
  have P:photonBase∈A.domain:=mem_of_mem_nhds A.domain_mem_nhds
  obtain ⟨R,H,U,C⟩:=A.actual_regular P
  have R0:RegularEF a 0 0 0 (A.Y photonBase) (A.D photonBase):=R
  have E:=static_master_slope ha hot R0 U
  rw [H] at E
  intro Z
  change A.source photonBase=0 at Z
  rw [Z,zero_mul] at E
  exact one_ne_zero E.2

theorem photon_joint_domain_mem_nhds {a:ℝ} (ha:0≤a) (hot:a<3):
    photonJointDomain a ha hot∈𝓝 photonBase:=by
  have C:ContinuousAt (photonJointU a ha hot) photonBase:=(photonChart a ha hot).source_continuousAt
  have P:(photonChart a ha hot).domain∈𝓝 photonBase:=(photonChart a ha hot).domain_mem_nhds
  have N:=C.tendsto.eventually_ne (photon_base_source_nonzero ha hot)
  filter_upwards [P,N] with p P N
  exact ⟨P,N⟩

theorem actual_photon_joint_regular {a:ℝ} (ha:0≤a) (hot:a<3) {p:FrobParameter}
    (P:p∈photonJointDomain a ha hot):
    RegularEF a p.1 p.2.1 p.2.2 (photonJointY a ha hot p) (photonJointD a ha hot p)∧
    photonJointY a ha hot p 0=1∧canonical p.2.2 (photonJointY a ha hot p) (photonJointD a ha hot p)=
      photonJointG a ha hot p:=by
  let A:=photonChart a ha hot
  obtain ⟨R,H,U,C⟩:=A.actual_regular P.1
  have B:=R.scale (photonJointU a ha hot p)⁻¹
  have U0:A.Y p 0=photonJointU a ha hot p:=U
  refine ⟨B,?_,?_⟩
  · unfold photonJointY
    change (photonJointU a ha hot p)⁻¹*A.Y p 0=1
    rw [U0,inv_mul_cancel₀ P.2]
  · unfold canonical photonJointY photonJointD photonJointG
    rw [←C]
    unfold canonical
    ring

theorem photon_joint_base_field {a:ℝ} (ha:0≤a) (hot:a<3):
    EqOn (photonJointY a ha hot photonBase) (staticX a) (Icc 0 1):=by
  have P:=mem_of_mem_nhds (photon_joint_domain_mem_nhds ha hot)
  have R:=actual_photon_joint_regular ha hot P
  have E:=actual_static_master_closed_form ha hot R.1 R.2.1
  intro u U
  rw [E.1 U,←staticX_eq]

theorem photon_joint_field_continuousAt {a:ℝ} (ha:0≤a) (hot:a<3) {u:ℝ} (U:u∈Icc 0 1):
    ContinuousAt (fun p=>photonJointY a ha hot p u) photonBase:=by
  let A:=photonChart a ha hot
  have C:ContinuousAt (photonJointU a ha hot) photonBase:=A.source_continuousAt
  have D:=A.Y_continuousAt U
  exact (C.inv₀ (photon_base_source_nonzero ha hot)).mul D

theorem photon_joint_green_analytic {a K c:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:(K,c,s)∈photonJointDomain a ha hot):
    AnalyticAt ℂ (fun z=>photonJointG a ha hot (K,c,z)) s:=
  ((photonChart a ha hot).canon_frequency_analytic P.1).div
    ((photonChart a ha hot).source_frequency_analytic P.1) P.2

lemma photon_physical_tendsto {ι:Type*} {l:Filter ι} {a:ℝ} (ha:0≤a)
    {K:ι→ℝ} {s:ι→ℂ} (KL:Tendsto K l (𝓝 0)) (SL:Tendsto s l (𝓝 0)):
    Tendsto (fun i=>photonContinuedP a (K i) (s i)) l (𝓝 photonBase):=by
  have R:Tendsto (fun i=>rootM a (K i)) l (𝓝 0):=by
    simpa only [Function.comp_def,rootM_zero ha] using ((rootM_cont a).tendsto 0).comp KL
  exact KL.prodMk_nhds (R.prodMk_nhds SL)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
