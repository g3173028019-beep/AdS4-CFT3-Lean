import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusJointTransfer
/-!
# Common resolvent continuity, in its actual trajectory norm
First isolate the Banach operator statement, avoiding
repeated elaboration of the physical radial coefficient
spaces. The fixed resolvent is continuous at any base
joint parameter whose operator has norm less than one.
-/
noncomputable section
set_option maxHeartbeats 160000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open AdS4CFT3.Scalar.Thermal.Polar.Frequency

lemma joint_resolve_continuousAt {E X:Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace X]
    {p₀:X} {T:X→Op E} {g:X→E} (TC:ContinuousAt T p₀) (GC:ContinuousAt g p₀)
    (N:‖T p₀‖<1):ContinuousAt (fun p=>(Ring.inverse (1-T p)) (g p)) p₀:=by
  have I:IsUnit (1-T p₀):=IsUnit.one_sub_of_norm_lt_one N
  have invC:ContinuousAt Ring.inverse (1-T p₀):=(show AnalyticAt ℂ Ring.inverse (1-T p₀) from analyticAt_inverse I.unit).continuousAt
  have A:ContinuousAt (fun p=>(1:Op E)-T p) p₀:=continuousAt_const.sub TC
  have B:ContinuousAt (fun p=>Ring.inverse (1-T p)) p₀:=invC.comp (f:=fun p:X=>(1:Op E)-T p) A
  exact B.clm_apply GC

theorem rnJointTrajectory_continuousAt {a r σ cap K c:ℝ} (ha:0≤a) (hot:a<3)
    (R:0<r) (R1:r≤1) (sp:0<σ) (Rc:r≤frobJointRadius cap) (C:frobGrowth a K c<cap)
    (M:‖rnJointMatrix a r ha hot R (K,c,0)‖<σ) (H:ℂ):
    ContinuousAt (rnJointTrajectory a r σ ha hot R R1 sp H) ((K,c,(0:ℂ)):FrobParameter):=by
  exact (restored σ).continuous.continuousAt.comp
    (joint_resolve_continuousAt
      (rnJointOperator_continuous a r σ ha hot R R1 sp).continuousAt
      (rnJointForce_continuousAt hot R Rc C H)
      (rnJointOperator_small ha hot R R1 sp M))

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
