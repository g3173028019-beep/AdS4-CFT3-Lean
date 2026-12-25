import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointPathContinuity
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusActualGlue
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# Common analytically continued RN radial chart around any real spectral center
The earlier shear family used the special threshold
(K,c)=(0,c₀). The general fixed-radius chart chosen at
any real (K*,c*,0) is needed for the photon threshold
and further physical response branches. Its common cap,
match radius and Banach-resolvent damping are immutable
within the joint neighborhood. The field is the actual
unit-horizon normal solution of the original EF ODE.
-/
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

structure CrossingChart (a:ℝ) (ha:0≤a) (hot:a<3) where
  Kstar:ℝ
  cstar:ℝ
  cap:ℝ
  r:ℝ
  rpos:0<r
  rlt:r<1
  rcap:r<frobJointRadius cap
  capstrict:frobGrowth a Kstar cstar<cap
  σ:ℝ
  σpos:0<σ
  σbound:‖rnJointMatrix a r ha hot rpos (Kstar,cstar,0)‖<σ

namespace CrossingChart
variable {a:ℝ} {ha:0≤a} {hot:a<3}

def base (A:CrossingChart a ha hot):FrobParameter:=(A.Kstar,A.cstar,0)

def standard (ha:0≤a) (hot:a<3) (K c:ℝ):CrossingChart a ha hot:=by
  let cap:=frobGrowth a K c+1
  let r:=1/(16*cap)
  have C:1≤cap:=by dsimp [cap];linarith [frobGrowth_ge_one hot K c]
  have Cp:0<cap:=zero_lt_one.trans_le C
  have R:0<r:=by dsimp [r];positivity
  have R1:r<1:=by
    dsimp [r]
    apply (div_lt_iff₀ (show 0<16*cap by positivity)).mpr
    linarith
  have Rc:r<frobJointRadius cap:=by
    dsimp [r,frobJointRadius]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let M:=rnJointMatrix a r ha hot R (K,c,0)
  exact ⟨K,c,cap,r,R,R1,Rc,by dsimp [cap];linarith,‖M‖+1,by positivity,lt_add_one _⟩

def op (A:CrossingChart a ha hot) (p:FrobParameter):Traj A.r 1→L[ℂ]Traj A.r 1:=
  rnJointOperator a A.r A.σ ha hot A.rpos A.rlt.le A.σpos p
def domain (A:CrossingChart a ha hot):Set FrobParameter:=
  {p|p∈frobJointDomain a A.cap∧p.2.2∈frobOpenDisk a∧‖A.op p‖<1}
def traj (A:CrossingChart a ha hot) (p:FrobParameter):Traj A.r 1:=
  rnJointTrajectory a A.r A.σ ha hot A.rpos A.rlt.le A.σpos 1 p

theorem domain_mem_nhds (A:CrossingChart a ha hot):A.domain∈𝓝 A.base:=by
  have P:=frobJointDomain_mem_nhds hot A.capstrict
  have Z0:(0:ℂ)∈frobOpenDisk a:=by
    change ‖(0:ℂ)‖<hotKappa a/4
    rw [norm_zero];have K:=frob_kappa_pos hot;positivity
  have S:∀ᶠ p in 𝓝 A.base,p.2.2∈frobOpenDisk a:=
    (continuous_snd.snd.tendsto A.base).eventually ((frobOpenDisk_isOpen a).mem_nhds Z0)
  have OC:Continuous A.op:=rnJointOperator_continuous a A.r A.σ ha hot A.rpos A.rlt.le A.σpos
  have NC:Continuous (fun t:Traj A.r 1→L[ℂ]Traj A.r 1=>‖t‖):=@continuous_norm (Traj A.r 1→L[ℂ]Traj A.r 1) _
  have C:Continuous (fun p=>‖A.op p‖):=NC.comp OC
  have T:‖A.op A.base‖<1:=rnJointOperator_small ha hot A.rpos A.rlt.le A.σpos A.σbound
  have E:∀ᶠ p in 𝓝 A.base,‖A.op p‖<1:=(C.tendsto A.base).eventually (Iio_mem_nhds T)
  filter_upwards [P,S,E] with p P S E
  exact ⟨P,S,E⟩

lemma lt_radius (A:CrossingChart a ha hot) {p:FrobParameter} (P:p∈A.domain):
    A.r<frobRadius a p.1 p.2.1:=A.rcap.trans_le (frobJointRadius_le hot P.1)

def Y (A:CrossingChart a ha hot) (p:FrobParameter):ℝ→ℂ:=
  reverseField (gluedHorizonField a p.1 p.2.1 A.r p.2.2 1 (extField A.rlt.le (A.traj p)))
def D (A:CrossingChart a ha hot) (p:FrobParameter):ℝ→ℂ:=
  reverseSlope (gluedHorizonSlope a p.1 p.2.1 A.r p.2.2 1 (extSlope A.rlt.le (A.traj p)))
def source (A:CrossingChart a ha hot) (p:FrobParameter):ℂ:=rnUVSource A.rlt.le (A.traj p)
def canon (A:CrossingChart a ha hot) (p:FrobParameter):ℂ:=rnUVCanonical A.rlt.le p.2.2 (A.traj p)

theorem actual_regular (A:CrossingChart a ha hot) {p:FrobParameter} (P:p∈A.domain):
    RegularEF a p.1 p.2.1 p.2.2 (A.Y p) (A.D p)∧A.Y p 1=1∧
      A.Y p 0=A.source p∧canonical p.2.2 (A.Y p) (A.D p)=A.canon p:=by
  have I:IsUnit (1-A.op p):=IsUnit.one_sub_of_norm_lt_one (x:=A.op p) P.2.2
  have T:=rnJointTrajectory_actual ha hot A.rpos A.rlt.le A.σpos 1 p I
  have B:=actual_reflected_glued_RN ha hot A.rpos A.rlt (A.lt_radius P) P.1.1 T
  have Y0:A.Y p 0=extField A.rlt.le (A.traj p) 1:=B.2.2.1
  have D0:A.D p 0= -extSlope A.rlt.le (A.traj p) 1:=B.2.2.2
  refine ⟨B.1,B.2.1,?_,?_⟩
  · rw [Y0]
    unfold source rnUVSource extField
    rw [extRad_at _ ⟨A.rlt.le,le_rfl⟩]
  · unfold canon canonical rnUVCanonical
    rw [Y0,D0]
    unfold extSlope extField rnUVSource
    rw [extRad_at _ ⟨A.rlt.le,le_rfl⟩]

theorem traj_continuousAt (A:CrossingChart a ha hot):ContinuousAt A.traj A.base:=
  rnJointTrajectory_continuousAt ha hot A.rpos A.rlt.le A.σpos A.rcap.le A.capstrict A.σbound 1

theorem source_frequency_analytic (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ}
    (P:(K,c,s)∈A.domain):AnalyticAt ℂ (fun z=>A.source (K,c,z)) s:=by
  have I:IsUnit (1-A.op (K,c,s)):=IsUnit.one_sub_of_norm_lt_one (x:=A.op (K,c,s)) P.2.2
  exact rnUVSource_analytic A.rlt.le (rnJointTrajectory_frequency_analytic ha hot A.rpos A.rlt.le
    A.σpos (A.lt_radius P) 1 P.2.1 I)

theorem canon_frequency_analytic (A:CrossingChart a ha hot) {K c:ℝ} {s:ℂ}
    (P:(K,c,s)∈A.domain):AnalyticAt ℂ (fun z=>A.canon (K,c,z)) s:=by
  have I:IsUnit (1-A.op (K,c,s)):=IsUnit.one_sub_of_norm_lt_one (x:=A.op (K,c,s)) P.2.2
  exact rnUVCanonical_analytic A.rlt.le (rnJointTrajectory_frequency_analytic ha hot A.rpos A.rlt.le
    A.σpos (A.lt_radius P) 1 P.2.1 I)

end CrossingChart
end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
