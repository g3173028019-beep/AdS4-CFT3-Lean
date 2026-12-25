import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointPathContinuity
import AdS4CFT3.HydroElectricRNFiniteKHotShearHydroWronskian
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusActualGlue
/-!
# One genuine jointly controlled family around the hot shear threshold
At p₀=(K,c,s)=(0,c₀,0), choose one explicit growth cap,
one positive radius r, and one exterior damping σ larger
than the base matrix norm. These choices are fixed for
every nearby K,c,s. The true normalized physical field
and UV source are then built from the common horizon
series, actual exterior resolvent and exact C¹ gluing.
At p₀ this solution is exactly the genuine u-field.
-/
noncomputable section
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open HotShearHydro

def shearBase (a:ℝ):FrobParameter:=(0,c0 a,0)
def shearCap (a:ℝ):ℝ:=frobGrowth a 0 (c0 a)+1
def shearMatch (a:ℝ):ℝ:=1/(16*shearCap a)

lemma shear_cap_pos {a:ℝ} (hot:a<3):0<shearCap a:=by
  unfold shearCap
  linarith [frobGrowth_ge_one hot 0 (c0 a)]
lemma shear_match_pos {a:ℝ} (hot:a<3):0<shearMatch a:=by
  unfold shearMatch
  have C:=shear_cap_pos hot
  positivity
lemma shear_match_lt_one {a:ℝ} (hot:a<3):shearMatch a<1:=by
  unfold shearMatch
  have C:1≤shearCap a:=by unfold shearCap;linarith [frobGrowth_ge_one hot 0 (c0 a)]
  apply (div_lt_iff₀ (show 0<16*shearCap a by positivity)).mpr
  linarith
lemma shear_match_le_common {a:ℝ} (hot:a<3):shearMatch a≤frobJointRadius (shearCap a):=by
  unfold shearMatch frobJointRadius
  have C:=shear_cap_pos hot
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma shear_match_lt_radius {a:ℝ} (hot:a<3) {p:FrobParameter}
    (P:p∈frobJointDomain a (shearCap a)):shearMatch a<frobRadius a p.1 p.2.1:=by
  apply lt_of_lt_of_le _ (frobJointRadius_le hot P)
  unfold shearMatch frobJointRadius
  have C:=shear_cap_pos hot
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

def shearSigma (a:ℝ) (ha:0≤a) (hot:a<3):ℝ:=
  ‖rnJointMatrix a (shearMatch a) ha hot (shear_match_pos hot) (shearBase a)‖+1
lemma shear_sigma_pos {a:ℝ} (ha:0≤a) (hot:a<3):0<shearSigma a ha hot:=by unfold shearSigma;positivity

def shearJointT (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):
    Traj (shearMatch a) 1→L[ℂ]Traj (shearMatch a) 1:=
  rnJointOperator a (shearMatch a) (shearSigma a ha hot) ha hot
    (shear_match_pos hot) (shear_match_lt_one hot).le (shear_sigma_pos ha hot) p

def shearJointDomain (a:ℝ) (ha:0≤a) (hot:a<3):Set FrobParameter:=
  {p|p∈frobJointDomain a (shearCap a)∧p.2.2∈frobOpenDisk a∧‖shearJointT a ha hot p‖<1}

lemma shearJointDomain_mem_nhds {a:ℝ} (ha:0≤a) (hot:a<3):
    shearJointDomain a ha hot∈𝓝 (shearBase a):=by
  have C:frobGrowth a 0 (c0 a)<shearCap a:=by unfold shearCap;linarith
  have P:=frobJointDomain_mem_nhds hot C
  have Z0:(0:ℂ)∈frobOpenDisk a:=by
    change ‖(0:ℂ)‖<hotKappa a/4
    rw [norm_zero]
    have kp:=frob_kappa_pos hot
    positivity
  have S:∀ᶠ p in 𝓝 (shearBase a),p.2.2∈frobOpenDisk a:=
    (continuous_snd.snd.tendsto (shearBase a)).eventually ((frobOpenDisk_isOpen a).mem_nhds Z0)
  have C0:Continuous (shearJointT a ha hot):=
    rnJointOperator_continuous a (shearMatch a) (shearSigma a ha hot) ha hot
      (shear_match_pos hot) (shear_match_lt_one hot).le (shear_sigma_pos ha hot)
  have M:‖rnJointMatrix a (shearMatch a) ha hot (shear_match_pos hot) (shearBase a)‖<
      shearSigma a ha hot:=by unfold shearSigma;linarith
  have T:‖shearJointT a ha hot (shearBase a)‖<1:=
    rnJointOperator_small ha hot (shear_match_pos hot) (shear_match_lt_one hot).le
      (shear_sigma_pos ha hot) M
  have NC:Continuous (fun t:Traj (shearMatch a) 1→L[ℂ]Traj (shearMatch a) 1=>‖t‖):=
    @continuous_norm (Traj (shearMatch a) 1→L[ℂ]Traj (shearMatch a) 1) _
  have Cn:Continuous (fun p=>‖shearJointT a ha hot p‖):=NC.comp C0
  have Q:∀ᶠ p in 𝓝 (shearBase a),‖shearJointT a ha hot p‖<1:=
    (Cn.tendsto (shearBase a)).eventually (Iio_mem_nhds T)
  filter_upwards [P,S,Q] with p P S Q
  exact ⟨P,S,Q⟩

def shearJointTrajectory (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):Traj (shearMatch a) 1:=
  rnJointTrajectory a (shearMatch a) (shearSigma a ha hot) ha hot
    (shear_match_pos hot) (shear_match_lt_one hot).le (shear_sigma_pos ha hot) 1 p

def shearJointY (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℝ→ℂ:=
  reverseField (gluedHorizonField a p.1 p.2.1 (shearMatch a) p.2.2 1
    (extField (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p)))
def shearJointD (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℝ→ℂ:=
  reverseSlope (gluedHorizonSlope a p.1 p.2.1 (shearMatch a) p.2.2 1
    (extSlope (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p)))

def shearJointSource (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℂ:=
  rnUVSource (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p)
def shearJointCanonical (a:ℝ) (ha:0≤a) (hot:a<3) (p:FrobParameter):ℂ:=
  rnUVCanonical (shear_match_lt_one hot).le p.2.2 (shearJointTrajectory a ha hot p)

theorem actual_shear_joint_regular {a:ℝ} (ha:0≤a) (hot:a<3) {p:FrobParameter}
    (P:p∈shearJointDomain a ha hot):
    RegularEF a p.1 p.2.1 p.2.2 (shearJointY a ha hot p) (shearJointD a ha hot p)∧
    shearJointY a ha hot p 1=1∧shearJointY a ha hot p 0=shearJointSource a ha hot p∧
    canonical p.2.2 (shearJointY a ha hot p) (shearJointD a ha hot p)=shearJointCanonical a ha hot p:=by
  have I:IsUnit (1-shearJointT a ha hot p):=IsUnit.one_sub_of_norm_lt_one (x:=shearJointT a ha hot p) P.2.2
  have A:=rnJointTrajectory_actual ha hot (shear_match_pos hot) (shear_match_lt_one hot).le
    (shear_sigma_pos ha hot) 1 p I
  have B:=actual_reflected_glued_RN ha hot (shear_match_pos hot) (shear_match_lt_one hot)
    (shear_match_lt_radius hot P.1) P.1.1 A
  refine ⟨B.1,B.2.1,?_,?_⟩
  · have E:=B.2.2.1
    change shearJointY a ha hot p 0=
      extField (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p) 1 at E
    rw [E]
    unfold shearJointSource rnUVSource extField
    rw [extRad_at _ ⟨(shear_match_lt_one hot).le,le_rfl⟩]
  · have Y0:=B.2.2.1
    have D0:=B.2.2.2
    change shearJointY a ha hot p 0=extField (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p) 1 at Y0
    change shearJointD a ha hot p 0= -extSlope (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p) 1 at D0
    unfold shearJointCanonical rnUVCanonical canonical
    rw [Y0,D0]
    unfold extField extSlope rnUVSource
    rw [extRad_at _ ⟨(shear_match_lt_one hot).le,le_rfl⟩]

theorem shear_joint_base_actual {a:ℝ} (ha:0≤a) (hot:a<3):
    EqOn (shearJointY a ha hot (shearBase a)) ufield (Icc 0 1)∧
    EqOn (shearJointD a ha hot (shearBase a)) (fun _=>1) (Icc 0 1):=by
  have P:shearBase a∈shearJointDomain a ha hot:=mem_of_mem_nhds (shearJointDomain_mem_nhds ha hot)
  have B:=actual_shear_joint_regular ha hot P
  have C:RegularEF a 0 (c0 a) 0 (shearJointY a ha hot (shearBase a))
      (shearJointD a ha hot (shearBase a)):=B.1
  have E:=horizon_unique ha hot (by norm_num) C (static_radial_shear_regular a)
    (by simpa [ufield] using B.2.1)
  exact ⟨E,slope_eqOn C (static_radial_shear_regular a) E⟩

theorem shear_joint_trajectory_continuousAt {a:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousAt (shearJointTrajectory a ha hot) (shearBase a):=
  rnJointTrajectory_continuousAt ha hot (shear_match_pos hot) (shear_match_lt_one hot).le
    (shear_sigma_pos ha hot) (shear_match_le_common hot)
    (show frobGrowth a 0 (c0 a)<shearCap a from by unfold shearCap;linarith)
    (show ‖rnJointMatrix a (shearMatch a) ha hot (shear_match_pos hot) (shearBase a)‖<
      shearSigma a ha hot from by unfold shearSigma;linarith) 1

theorem shear_joint_frequency_analytic {a:ℝ} (ha:0≤a) (hot:a<3) {K c:ℝ} {s₀:ℂ}
    (P:(K,c,s₀)∈shearJointDomain a ha hot):
    AnalyticAt ℂ (fun s=>shearJointSource a ha hot (K,c,s)) s₀:=by
  have I:IsUnit (1-shearJointT a ha hot (K,c,s₀)):=IsUnit.one_sub_of_norm_lt_one (x:=shearJointT a ha hot (K,c,s₀)) P.2.2
  have Q:=rnJointTrajectory_frequency_analytic ha hot (shear_match_pos hot) (shear_match_lt_one hot).le
    (shear_sigma_pos ha hot) (shear_match_lt_radius hot P.1) 1 P.2.1 I
  exact rnUVSource_analytic (shear_match_lt_one hot).le Q

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
