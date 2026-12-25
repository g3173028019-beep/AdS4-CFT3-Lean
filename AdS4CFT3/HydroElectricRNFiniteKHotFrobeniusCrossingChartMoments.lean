import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCrossingChart
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCommonMoments
/-!
# General physical crossing chart: jointly continuous weighted moments
On the common analytic horizon interval, the geometric
majorant gives a uniform unit-horizon field cap. On the
common exterior interval, the actual continuous trajectory
in the path norm gives the cap. For any bounded continuous
radial weight, actual weighted moments of the full field
therefore converge by dominated convergence. This general
result supports photon and other thresholds without
rederiving separate moment estimates.
-/
noncomputable section
set_option maxHeartbeats 170000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius.CrossingChart
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
variable {a:ℝ} {ha:0≤a} {hot:a<3}

lemma Y_local (A:CrossingChart a ha hot) (p:FrobParameter) {u:ℝ} (X:1-u≤A.r):
    A.Y p u=frobField a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ):=by
  unfold Y reverseField gluedHorizonField
  rw [joinRadial_eq_left X]
  rfl

lemma Y_exterior (A:CrossingChart a ha hot) (p:FrobParameter) {u:ℝ} (X:A.r<1-u):
    A.Y p u=extField A.rlt.le (A.traj p) (1-u):=by
  unfold Y reverseField gluedHorizonField
  rw [joinRadial_eq_right X]

lemma local_radius (A:CrossingChart a ha hot) {u:ℝ} (U:u∈Icc 0 1) (X:1-u≤A.r):
    ‖((1-u:ℝ):ℂ)‖≤frobJointRadius A.cap:=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [U.2])]
  exact X.trans A.rcap.le

theorem Y_continuousAt (A:CrossingChart a ha hot) {u:ℝ} (U:u∈Icc 0 1):
    ContinuousAt (fun p=>A.Y p u) A.base:=by
  by_cases X:1-u≤A.r
  · obtain ⟨C,_⟩:=frob_fixed_match_joint_continuousAt hot A.capstrict (1:ℂ) _ (A.local_radius U X)
    have E:(fun p=>A.Y p u)=(fun p:FrobParameter=>frobField a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ)):=by
      funext p;exact A.Y_local p X
    rw [E]
    exact C
  · have E:(fun p=>A.Y p u)=(fun p=>extField A.rlt.le (A.traj p) (1-u)):=by
      funext p;exact A.Y_exterior p (lt_of_not_ge X)
    rw [E]
    unfold extField extRad
    exact continuousAt_pi.mp (((ContinuousMap.evalCLM ℂ _).continuous.continuousAt).comp
      A.traj_continuousAt) 0

def fieldCap (A:CrossingChart a ha hot):ℝ:=4+‖A.traj A.base‖+1
theorem fieldCap_nonneg (A:CrossingChart a ha hot):0≤A.fieldCap:=by unfold fieldCap;positivity
lemma Y_exterior_bound (A:CrossingChart a ha hot) (p:FrobParameter) {u:ℝ} (X:A.r<1-u):
    ‖A.Y p u‖≤‖A.traj p‖:=by
  rw [A.Y_exterior p X]
  unfold extField extRad
  exact (norm_le_pi_norm _ 0).trans ((A.traj p).norm_coe_le_norm _)

theorem eventually_bounded (A:CrossingChart a ha hot):
    ∀ᶠ p in 𝓝 A.base,∀u∈Icc (0:ℝ) 1,‖A.Y p u‖≤A.fieldCap:=by
  have T:∀ᶠ p in 𝓝 A.base,‖A.traj p‖<‖A.traj A.base‖+1:=
    A.traj_continuousAt.norm.tendsto.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [T,A.domain_mem_nhds] with p B P
  intro u U
  by_cases X:1-u≤A.r
  · rw [A.Y_local p X]
    exact (frob_joint_field_bound_unit hot P.1 (A.local_radius U X)).trans
      (by unfold fieldCap;linarith [norm_nonneg (A.traj A.base)])
  · exact (A.Y_exterior_bound p (lt_of_not_ge X)).trans (by unfold fieldCap;linarith)

theorem weighted_moment_continuousAt (A:CrossingChart a ha hot) {w:ℝ→ℂ}
    (W:ContinuousOn w (Icc 0 1)) {M:ℝ} (Mw:∀u∈Icc (0:ℝ) 1,‖w u‖≤M):
    Tendsto (fun p=>∫u in (0:ℝ)..1,w u*A.Y p u) (𝓝 A.base)
      (𝓝 (∫u in (0:ℝ)..1,w u*A.Y A.base u)):=by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>M*A.fieldCap)
  · filter_upwards [A.domain_mem_nhds] with p P
    rw [uIoc_of_le zero_le_one]
    have C:ContinuousOn (fun u=>w u*A.Y p u) (Icc 0 1):=W.mul (A.actual_regular P).1.fieldC
    exact (C.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [A.eventually_bounded] with p P
    apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    have U':u∈Icc 0 1:=Ioc_subset_Icc_self U
    rw [norm_mul]
    exact mul_le_mul (Mw u U') (P u U') (norm_nonneg _) ((norm_nonneg _).trans (Mw u U'))
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    exact tendsto_const_nhds.mul (A.Y_continuousAt (Ioc_subset_Icc_self U)).tendsto

theorem source_continuousAt (A:CrossingChart a ha hot):ContinuousAt A.source A.base:=by
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨A.rlt.le,le_rfl⟩⟩:Icc A.r (1:ℝ))).continuous.continuousAt).comp
    A.traj_continuousAt
  exact continuousAt_pi.mp B 0

theorem canon_continuousAt (A:CrossingChart a ha hot):ContinuousAt A.canon A.base:=by
  have B:=((ContinuousMap.evalCLM ℂ (⟨1,⟨A.rlt.le,le_rfl⟩⟩:Icc A.r (1:ℝ))).continuous.continuousAt).comp
    A.traj_continuousAt
  have D:=continuousAt_pi.mp B (1:Fin 5)
  have S:ContinuousAt (fun p:FrobParameter=>p.2.2) A.base:=continuous_snd.snd.continuousAt
  exact D.neg.sub (S.mul A.source_continuousAt)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius.CrossingChart
