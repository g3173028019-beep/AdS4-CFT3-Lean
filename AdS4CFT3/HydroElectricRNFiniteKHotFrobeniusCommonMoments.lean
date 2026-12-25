import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCommonFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Actual jointly continued RN field moments
The fixed horizon radius and the common exterior trajectory
give a genuine jointly continuous field on the entire
closed radial interval, with a uniform local norm cap.
No assumption of continuity across the frequency axis
is imposed on retarded data: the negative-Re field is
the analytically continued horizon-regular solution.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open HotShearHydro

lemma shear_joint_local_formula {a:ℝ} (ha:0≤a) (hot:a<3) (p:FrobParameter) {u:ℝ}
    (X:1-u≤shearMatch a):
    shearJointY a ha hot p u=frobField a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ):=by
  unfold shearJointY reverseField gluedHorizonField
  rw [joinRadial_eq_left X]
  rfl

lemma shear_joint_exterior_formula {a:ℝ} (ha:0≤a) (hot:a<3) (p:FrobParameter) {u:ℝ}
    (X:shearMatch a<1-u):
    shearJointY a ha hot p u=extField (shear_match_lt_one hot).le
      (shearJointTrajectory a ha hot p) (1-u):=by
  unfold shearJointY reverseField gluedHorizonField
  rw [joinRadial_eq_right X]

lemma shear_local_radius {a u:ℝ} (hot:a<3) (U:u∈Icc 0 1) (X:1-u≤shearMatch a):
    ‖((1-u:ℝ):ℂ)‖≤frobJointRadius (shearCap a):=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [U.2])]
  exact X.trans (shear_match_le_common hot)

theorem shear_joint_field_continuousAt {a:ℝ} (ha:0≤a) (hot:a<3) {u:ℝ} (U:u∈Icc 0 1):
    ContinuousAt (fun p=>shearJointY a ha hot p u) (shearBase a):=by
  by_cases X:1-u≤shearMatch a
  · have C:frobGrowth a 0 (c0 a)<shearCap a:=by unfold shearCap;linarith
    obtain ⟨A,_⟩:=frob_fixed_match_joint_continuousAt hot C (1:ℂ) _ (shear_local_radius hot U X)
    have E:(fun p=>shearJointY a ha hot p u)=
        (fun p:FrobParameter=>frobField a p.1 p.2.1 p.2.2 1 ((1-u:ℝ):ℂ)):=by
      funext p;exact shear_joint_local_formula ha hot p X
    rw [E]
    exact A
  · have X':shearMatch a<1-u:=lt_of_not_ge X
    have E:(fun p=>shearJointY a ha hot p u)=
        (fun p=>extField (shear_match_lt_one hot).le (shearJointTrajectory a ha hot p) (1-u)):=by
      funext p;exact shear_joint_exterior_formula ha hot p X'
    rw [E]
    unfold extField extRad
    exact (continuousAt_pi.mp (((ContinuousMap.evalCLM ℂ _).continuous.continuousAt).comp
      (shear_joint_trajectory_continuousAt ha hot))) 0

lemma frob_joint_field_bound_unit {a cap:ℝ} (hot:a<3) {p:FrobParameter} {x:ℂ}
    (P:p∈frobJointDomain a cap) (X:‖x‖≤frobJointRadius cap):
    ‖frobField a p.1 p.2.1 p.2.2 1 x‖≤4:=by
  let M:=fun n:ℕ=>2*(1/2:ℝ)^n
  have H:Summable M:=(summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).mul_left 2
  have B:∀n,‖frobTerm a p.1 p.2.1 p.2.2 1 x n‖≤M n:=by
    intro n;simpa only [M,norm_one,mul_one] using frob_joint_term_bound hot 1 P X n
  have N:Summable (fun n=>‖frobTerm a p.1 p.2.1 p.2.2 1 x n‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) B H
  unfold frobField
  refine (norm_tsum_le_tsum_norm N).trans ((N.tsum_le_tsum B H).trans_eq ?_)
  change (∑'n:ℕ,2*(1/2:ℝ)^n)=4
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)]
  norm_num

lemma shear_joint_exterior_bound {a:ℝ} (ha:0≤a) (hot:a<3) (p:FrobParameter) {u:ℝ}
    (X:shearMatch a<1-u):
    ‖shearJointY a ha hot p u‖≤‖shearJointTrajectory a ha hot p‖:=by
  rw [shear_joint_exterior_formula ha hot p X]
  unfold extField extRad
  exact (norm_le_pi_norm _ 0).trans ((shearJointTrajectory a ha hot p).norm_coe_le_norm _)

def shearFieldCap (a:ℝ) (ha:0≤a) (hot:a<3):ℝ:=
  4+‖shearJointTrajectory a ha hot (shearBase a)‖+1

lemma shear_joint_eventually_bounded {a:ℝ} (ha:0≤a) (hot:a<3):
    ∀ᶠ p in 𝓝 (shearBase a),∀u∈Icc (0:ℝ) 1,‖shearJointY a ha hot p u‖≤shearFieldCap a ha hot:=by
  have T:∀ᶠ p in 𝓝 (shearBase a),‖shearJointTrajectory a ha hot p‖<
      ‖shearJointTrajectory a ha hot (shearBase a)‖+1:=
    (shear_joint_trajectory_continuousAt ha hot).norm.tendsto.eventually
      (Iio_mem_nhds (lt_add_one _))
  filter_upwards [T,shearJointDomain_mem_nhds ha hot] with p B P
  intro u U
  by_cases X:1-u≤shearMatch a
  · rw [shear_joint_local_formula ha hot p X]
    exact (frob_joint_field_bound_unit hot P.1 (shear_local_radius hot U X)).trans
      (by unfold shearFieldCap;linarith [norm_nonneg (shearJointTrajectory a ha hot (shearBase a))])
  · exact (shear_joint_exterior_bound ha hot p (lt_of_not_ge X)).trans
      (by unfold shearFieldCap;linarith)

theorem shear_joint_actual_moment_limit {a:ℝ} (ha:0≤a) (hot:a<3) (n:ℕ):
    Tendsto (fun p=>shearMoment n (shearJointY a ha hot p)) (𝓝 (shearBase a))
      (𝓝 (1/((n:ℂ)+2))):=by
  rw [←static_shear_moment]
  unfold shearMoment
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>shearFieldCap a ha hot)
  · filter_upwards [shearJointDomain_mem_nhds ha hot] with p P
    rw [uIoc_of_le zero_le_one]
    have A:ContinuousOn (fun u=>ufield u^n*shearJointY a ha hot p u) (Icc 0 1):=
      (Complex.continuous_ofReal.pow n).continuousOn.mul (actual_shear_joint_regular ha hot P).1.fieldC
    exact (A.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [shear_joint_eventually_bounded ha hot] with p B
    apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    have Z:‖ufield u‖≤1:=by
      unfold ufield;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1.le];exact U.2
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) Z) (norm_nonneg _)).trans
      (by simpa only [one_mul] using B u (Ioc_subset_Icc_self U))
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u U
    rw [uIoc_of_le zero_le_one] at U
    have B:=shear_joint_base_actual ha hot
    have Q:=shear_joint_field_continuousAt ha hot (Ioc_subset_Icc_self U)
    have T:=Q.tendsto
    change Tendsto (fun p=>shearJointY a ha hot p u) (𝓝 (shearBase a))
      (𝓝 (shearJointY a ha hot (shearBase a) u)) at T
    rw [B.1 (Ioc_subset_Icc_self U)] at T
    exact tendsto_const_nhds.mul T

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
