import AdS4CFT3.DiskBlackBraneOccupancyComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Classical C¹ regularity of the calibrating flow on the exterior cylinder

The dual-perimeter test must be a genuine regular vector field. Its
regularity is recovered from the solved radial ODE and the inverse
projection, not assumed from a variation of the solution family.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

private theorem c1_of_ode {f d : ℝ→ℝ} {I : Set ℝ} (O : IsOpen I)
    (D : ∀x∈I,HasDerivAt f (d x) x) (C : ContinuousOn d I) {x : ℝ} (hx : x∈I) : ContDiffAt ℝ 1 f x := by
  have H : ContDiffOn ℝ 1 f I := (contDiffOn_one_iff_derivWithin O.uniqueDiffOn).mpr
    ⟨fun y hy=>(D y hy).differentiableAt.differentiableWithinAt,
      C.congr (fun y hy=>(D y hy).hasDerivWithinAt.derivWithin (O.uniqueDiffOn y hy))⟩
  exact H.contDiffAt (O.mem_nhds hx)

theorem radialMetric_smooth {M z : ℝ} (ext : M*z^3<1) : ContDiffAt ℝ 1 (radialMetric M) z := by
  unfold radialMetric; apply contDiffAt_const.div
  · fun_prop
  · exact (sub_pos.mpr ext).ne'

theorem opticalDensity_smooth {M z : ℝ} (Z : z∈exteriorHeight M) : ContDiffAt ℝ 1 (opticalDensity M) z :=
  ((radialMetric_smooth Z.2).sqrt (radialMetric_pos Z.2).ne').div (contDiffAt_id.pow 2) (pow_ne_zero 2 Z.1.ne')

theorem properAltitude_smooth {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) :
    ContDiffAt ℝ 1 (properAltitude M R) ρ :=
  c1_of_ode isOpen_Ioo (fun x h=>properAltitude_d hM hr h)
    (fun x h=>(altitudeSlope_contAt hM hr h).continuousWithinAt) hx

theorem physical_slope_smooth {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    ContDiffAt ℝ 1 (transverseSlope M R) z := by
  apply c1_of_ode isOpen_Ioo (fun x h=>physical_depth_euler hM hr h) _ hz
  intro x hx
  have E := depth_branch_exterior hM hr (Ioo_subset_Ioc_self hx)
  have A := (radialMetric_d E).continuousAt
  have g : ContinuousAt (radialMetricPrime M) x := by unfold radialMetricPrime; fun_prop (disch := first | positivity | exact (sub_pos.mpr E).ne')
  have s := transverseSlope_contAt hM hr hx
  have r := (fixedDepth_dimension_derivative hM hr hx).continuousAt
  let T := A.add (s.pow 2)
  have hp := radialMetric_pos E
  apply ContinuousAt.continuousWithinAt
  exact ((T.div r (transverseExtent_pos hM hr hx).ne').add
    (((continuousAt_const.mul s).mul T).div (continuousAt_id.mul A) (mul_pos hx.1 hp).ne')).add
    ((s.mul g).div (continuousAt_const.mul A) (mul_pos (by norm_num : (0:ℝ)<2) hp).ne')

theorem leafNormal_smooth {M R ρ : ℝ} (hM : 0≤M) (hr : 0<R) (hx : ρ∈Ioo (0:ℝ) R) :
    ContDiffAt ℝ 1 (leafNormalR M R) ρ ∧ ContDiffAt ℝ 1 (leafNormalZ M R) ρ := by
  have U := properAltitude_smooth hM hr hx
  have H := properAltitude_inside hM hr hx
  have E := altitude_exterior hM hr hx
  have A := (radialMetric_smooth E.2).comp ρ U
  have S := (physical_slope_smooth hM hr H).comp ρ U
  have G := (A.add (S.pow 2)).sqrt (add_pos_of_pos_of_nonneg (radialMetric_pos E.2) (sq_nonneg _)).ne'
  exact ⟨(A.sqrt (radialMetric_pos E.2).ne').div G (depthRoot_pos E.2 _).ne',S.neg.div G (depthRoot_pos E.2 _).ne'⟩

/-- Independent coordinates (azimuth, transverse radius, holographic depth). -/
abbrev SpatialPoint := ℝ×ℝ×ℝ

theorem flow_spatial_smooth {M R : ℝ} {p : SpatialPoint} (hM : 0≤M) (hr : 0<R)
    (hx : p.2.1∈Ioo (0:ℝ) R) (Z : p.2.2∈exteriorHeight M) :
    ContDiffAt ℝ 1 (fun q:SpatialPoint=>horizontalFlow M R q.2.1 q.2.2) p ∧
    ContDiffAt ℝ 1 (fun q:SpatialPoint=>verticalFlow M R q.2.1 q.2.2) p := by
  have X : ContDiffAt ℝ 1 (fun q:SpatialPoint=>q.2.1) p := by fun_prop
  have Y : ContDiffAt ℝ 1 (fun q:SpatialPoint=>q.2.2) p := by fun_prop
  obtain ⟨A,B⟩ := leafNormal_smooth hM hr hx
  have NR : ContDiffAt ℝ 1 (fun q:SpatialPoint=>leafNormalR M R q.2.1) p := ContDiffAt.fun_comp (g:=leafNormalR M R) (f:=fun q:SpatialPoint=>q.2.1) p A X
  have NZ : ContDiffAt ℝ 1 (fun q:SpatialPoint=>leafNormalZ M R q.2.1) p := ContDiffAt.fun_comp (g:=leafNormalZ M R) (f:=fun q:SpatialPoint=>q.2.1) p B X
  have OD : ContDiffAt ℝ 1 (fun q:SpatialPoint=>opticalDensity M q.2.2) p := ContDiffAt.fun_comp (g:=opticalDensity M) (f:=fun q:SpatialPoint=>q.2.2) p (opticalDensity_smooth Z) Y
  unfold horizontalFlow verticalFlow
  exact ⟨(X.mul NR).mul OD,(X.mul NZ).mul (contDiffAt_const.div (Y.pow 2) (pow_ne_zero 2 Z.1.ne'))⟩

#print axioms flow_spatial_smooth
end AdS4CFT3.DiskThermal.BlackBrane
