import AdS4CFT3.HydroElectricRNFiniteKHotJointParameterCore
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Joint continuity of the true hot selected radial field and UV data

Every Picard iterate is jointly continuous in (K,c,s) on a
common-cap causal neighborhood. The proven uniform convergence
of those iterates yields joint outer field and slope continuity,
including at the normalizable homogeneous zero mode. There is
no division by the source at that singular point.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotJoint
open AdS4CFT3.Scalar.Thermal

theorem joint_iter_continuous {a M:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) (n:ℕ):
    ∀x∈Icc (0:ℝ) 1,ContinuousOn (fun z=>jointIter a H n z x) (domain a M):=by
  induction n with
  | zero=>intro x X;exact continuousOn_const
  | succ n ih=>
    intro x X
    let Y:=jointIter a H n
    let B:=2*jointCap a M H
    have B0:0≤B:=mul_nonneg (by norm_num) (joint_cap_nonnegative a M H)
    have C:∀z∈domain a M,Continuous (Y z):=
      fun z Z=>iterate_cont ha hot H Z.2 n
    have T:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun z=>Y z t) (domain a M):=
      fun t T=>ih t ⟨T.1.le,T.2⟩
    have U:∀z∈domain a M,∀t∈Ioc (0:ℝ) 1,‖Y z t‖≤B:=
      fun z Z t T=>joint_iter_bound ha hot H n Z ⟨T.1.le,T.2⟩
    change ContinuousOn (fun z=>H+∫t in (0:ℝ)..x,
      Jost.flux 0 1 (w a z.2.2) (load a z.1 z.2.1) (p a) (Y z) t) (domain a M)
    apply ContinuousOn.add continuousOn_const
    apply joint_integral_continuous X.1 (M:=M*B/gmin a)
    · exact fun z Z=>(common_patch ha hot Z).flux_meas (C z Z).continuousOn B0 (U z Z)
    · exact fun t T'=>joint_flux_continuous ha hot ⟨T'.1,T'.2.trans X.2⟩ C T U
    · exact fun z Z t _=>(common_patch ha hot Z).flux_bound B0 (U z Z) t

theorem joint_selected_continuous {a M:ℝ} (ha:0≤a) (hot:a<3) (H:ℂ) {x:ℝ} (X:x∈Icc 0 1):
    ContinuousOn (fun z=>jointSelected a ha hot H z x) (domain a M):=
  (joint_uniform ha hot H X).tendstoLocallyUniformlyOn.continuousOn
    (Eventually.of_forall (fun n=>joint_iter_continuous ha hot H n x X)).frequently

def jointSource (a:ℝ) (ha:0≤a) (hot:a<3) (z:Parameter):ℂ:=
  sourceCurve a z.1 z.2.1 ha hot z.2.2
def jointSlope (a:ℝ) (ha:0≤a) (hot:a<3) (z:Parameter):ℂ:=
  slopeCurve a z.1 z.2.1 ha hot z.2.2

theorem joint_source_continuous {a M:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (jointSource a ha hot) (domain a M):=
  joint_selected_continuous ha hot 1 (by norm_num)

theorem joint_slope_continuous {a M:ℝ} (ha:0≤a) (hot:a<3):
    ContinuousOn (jointSlope a ha hot) (domain a M):=by
  let Y:=jointSelected a ha hot 1
  have C:∀z∈domain a M,Continuous (Y z):=fun z Z=>selected_radialC ha hot Z.2
  have T:∀t∈Ioc (0:ℝ) 1,ContinuousOn (fun z=>Y z t) (domain a M):=
    fun t T=>joint_selected_continuous ha hot 1 ⟨T.1.le,T.2⟩
  have U:∀z∈domain a M,∀t∈Ioc (0:ℝ) 1,‖Y z t‖≤jointCap a M 1:=
    fun z Z t T=>joint_selected_bound ha hot 1 Z ⟨T.1.le,T.2⟩
  have F:=joint_flux_continuous ha hot (show (1:ℝ)∈Ioc 0 1 by norm_num) C T U
  have E:jointSlope a ha hot=
      -(fun z=>Jost.flux 0 1 (w a z.2.2) (load a z.1 z.2.1) (p a) (Y z) 1):=by
    funext z
    unfold jointSlope slopeCurve
    rw [light_flux_boundary]
    rfl
  rw [E]
  exact F.neg

def jointPhysicalField (a:ℝ) (ha:0≤a) (hot:a<3) (z:Parameter) (u:ℝ):ℂ:=
  jointSelected a ha hot 1 z (1-u)

lemma joint_physical_field_actual {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter}
    (Z:z∈domain a M):
    jointPhysicalField a ha hot z=
      incomingField (K:=z.1) (c:=z.2.1) ha hot Z.2 1:=by
  funext u
  unfold jointPhysicalField jointSelected incomingField reverseField
  rw [selected_eq ha hot 1 Z.2]

theorem joint_physical_field_continuous {a M:ℝ} (ha:0≤a) (hot:a<3) {u:ℝ} (U:u∈Icc 0 1):
    ContinuousOn (fun z=>jointPhysicalField a ha hot z u) (domain a M):=
  joint_selected_continuous ha hot 1 (reverse_maps U)

lemma joint_physical_field_radialC {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter} (Z:z∈domain a M):
    Continuous (jointPhysicalField a ha hot z):=
  (selected_radialC ha hot Z.2).comp (continuous_const.sub continuous_id)

lemma joint_physical_field_bound {a M:ℝ} (ha:0≤a) (hot:a<3) {z:Parameter} (Z:z∈domain a M)
    {u:ℝ} (U:u∈Icc 0 1):
    ‖jointPhysicalField a ha hot z u‖≤jointCap a M 1:=
  joint_selected_bound ha hot 1 Z (reverse_maps U)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotJoint
