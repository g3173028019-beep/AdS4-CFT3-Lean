import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointMatrix
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointNeighborhood
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusExteriorGerm
/-!
# Common actual exterior analytic trajectory with joint parameter continuity
Use one Bielecki decay σ chosen at the base matrix,
rather than selecting independent local solutions for
each momentum. The actual Volterra resolvent on
continuous trajectories is uniformly invertible in a
joint neighborhood. Its restored physical solution is
continuous in K,c,s at the base and holomorphic in s
wherever the resolvent is a unit. This is the common
analytic source family needed for physical small-K roots.
-/
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open AdS4CFT3.Scalar.Thermal.Polar.Frequency

def rnJointOperator (a r σ:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (R1:r≤1) (sp:0<σ)
    (p:FrobParameter):Traj r 1→L[ℂ]Traj r 1:=
  (dampIntegral R1 sp).comp (times (rnJointMatrix a r ha hot R p))

def rnJointSeed (a r:ℝ) (H:ℂ) (p:FrobParameter):Fin 5 → ℂ:=
  rnHorizonSeed a p.1 p.2.1 r H p.2.2

def rnJointForce (a r σ:ℝ) (H:ℂ) (p:FrobParameter):Traj r 1:=
  freeState σ (rnJointSeed a r H p)

def rnJointTrajectory (a r σ:ℝ) (ha:0≤a) (hot:a<3) (R:0<r) (R1:r≤1) (sp:0<σ)
    (H:ℂ) (p:FrobParameter):Traj r 1:=
  restored σ ((Ring.inverse (1-rnJointOperator a r σ ha hot R R1 sp p)) (rnJointForce a r σ H p))

theorem rnJointOperator_continuous (a r σ:ℝ) (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ):
    Continuous (rnJointOperator a r σ ha hot R R1 sp):=
  continuous_const.clm_comp (rnJointTimes_continuous a r ha hot R)

theorem rnJointSeed_continuousAt {a r cap K c:ℝ} (hot:a<3)
    (R:0<r) (Rc:r≤frobJointRadius cap) (C:frobGrowth a K c<cap) (H:ℂ):
    ContinuousAt (rnJointSeed a r H) ((K,c,(0:ℂ)):FrobParameter):=by
  have Z:‖(r:ℂ)‖≤frobJointRadius cap:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos R]
    exact Rc
  obtain ⟨L,D⟩:=frob_fixed_match_joint_continuousAt hot C H (r:ℂ) Z
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · simpa [rnJointSeed,rnHorizonSeed] using L
  · simpa [rnJointSeed,rnHorizonSeed] using D
  all_goals simpa [rnJointSeed,rnHorizonSeed] using (continuousAt_const (y:=(0:ℂ))
    (x:=((K,c,(0:ℂ)):FrobParameter)))

theorem rnJointForce_continuousAt {a r σ cap K c:ℝ} (hot:a<3)
    (R:0<r) (Rc:r≤frobJointRadius cap) (C:frobGrowth a K c<cap) (H:ℂ):
    ContinuousAt (rnJointForce a r σ H) ((K,c,(0:ℂ)):FrobParameter):=
  (freeState σ).continuous.continuousAt.comp (rnJointSeed_continuousAt hot R Rc C H)

theorem rnJointOperator_small {a r σ:ℝ} (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ) {p:FrobParameter}
    (M:‖rnJointMatrix a r ha hot R p‖<σ):
    ‖rnJointOperator a r σ ha hot R R1 sp p‖<1:=by
  apply ((dampIntegral R1 sp).opNorm_comp_le (times (rnJointMatrix a r ha hot R p))).trans_lt
  apply (mul_le_mul (dampIntegral_norm R1 sp) (times_bound _) (norm_nonneg _) (inv_nonneg.mpr sp.le)).trans_lt
  rwa [inv_mul_lt_iff₀ sp,mul_one]

theorem rnJointTrajectory_actual {a r σ:ℝ} (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ) (H:ℂ) (p:FrobParameter)
    (I:IsUnit (1-rnJointOperator a r σ ha hot R R1 sp p)):
    let W:=rnJointTrajectory a r σ ha hot R R1 sp H p
    RNExteriorOn a p.1 p.2.1 r p.2.2 H (extField R1 W) (extSlope R1 W):=by
  let T:=rnJointOperator a r σ ha hot R R1 sp p
  let g:=rnJointForce a r σ H p
  let u:=Ring.inverse (1-T) g
  have E:u=g+T u:=resolves_equation (A:=fun _:ℂ=>T) (z:=0) I g
  have Eq:u=freeState σ (rnJointSeed a r H p)+dampIntegral R1 sp
      (times (rnJointMatrix a r ha hot R p) u):=E
  have A:=restored_jet R1 sp Eq
  exact rnExterior_actual ha hot R R1 A.1 A.2

theorem rnJointTrajectory_frequency_analytic {a r σ K c:ℝ} (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ) (Rc:r<frobRadius a K c) (H:ℂ) {s₀:ℂ}
    (S:s₀∈frobOpenDisk a) (I:IsUnit (1-rnJointOperator a r σ ha hot R R1 sp (K,c,s₀))):
    AnalyticAt ℂ (fun s=>rnJointTrajectory a r σ ha hot R R1 sp H (K,c,s)) s₀:=by
  let T:=fun s=>rnJointOperator a r σ ha hot R R1 sp (K,c,s)
  let g:=fun s=>rnJointForce a r σ H (K,c,s)
  have TA:AnalyticAt ℂ T s₀:=integralTeam_analytic R1 sp (rnExterior_action_entire a K c r ha hot R s₀)
  have GA:AnalyticAt ℂ g s₀:=((freeState σ).analyticAt _).comp (rnHorizonSeed_analytic hot R Rc S)
  exact ((restored σ).analyticAt _).comp (analytic_selected TA GA I)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
