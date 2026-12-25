import AdS4CFT3.DiskBlackBraneLastDepthCurvature

/-!
# Algebraic local thermometry at the maximum intersection depth

At the threshold spacing D the function z*(d) has horizontal tangent
and a common nonzero Peano curvature from both sides. If the observed
height and curvature are T and K, the metric mass is exactly
M=(1−2TK)/T³. This requires neither inversion of the global entropy
response nor evaluation of the outer disk's slope. We distinguish the
second-order Peano limit from a claim of full twice differentiability.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def tipPeakCurvature (M r : ℝ) := (1-M*(capDepth M r)^3)/(2*capDepth M r)
def curvatureMass (T K : ℝ) := (1-2*T*K)/T^3

theorem actualDepth_at_threshold {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    actualContactDepth M r R (tipRadiusThreshold M r R)=capDepth M r := by
  let D := tipRadiusThreshold M r R
  have B := tipRadiusThreshold_bounds hM hr rR
  have P := actualContactDepth_spec hM hr rR B.1 (B.2.trans (lt_add_of_pos_right R hr))
  have T : LastRimPoint M r R D (capDepth M r) := by
    refine ⟨⟨capDepth_positive hr,le_rfl⟩,fun z I zt=>tip_last_contact hM hr rR ⟨I.1,zt⟩,
      Or.inl (contact_boundary_and_tip hM hr rR).2.2.1,?_⟩
    intro z hz p; exact False.elim ((not_lt_of_ge hz.2) p)
  exact (deepest_point_unique hM hr rR B.1 (B.2.trans (lt_add_of_pos_right R hr))).unique P T

theorem actualDepth_peak_derivative {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    HasDerivAt (actualContactDepth M r R) 0 (tipRadiusThreshold M r R) := by
  let D := tipRadiusThreshold M r R
  let T := capDepth M r
  let Z := actualContactDepth M r R
  have I : Tendsto (fun d:ℝ=>d) (𝓝[≠] D) (𝓝 D) := nhdsWithin_le_nhds
  have E := (I.const_sub D)
  rw [sub_self] at E
  have H := (boundary_contact_depth_curvature hM hr rR).mul E
  rw [mul_zero] at H
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with d (ne : d≠D)
  rw [slope_def_field,actualDepth_at_threshold hM hr rR]
  change (T-Z d)/(d-D)^2*(D-d)=(Z d-T)/(d-D)
  field_simp [(sub_ne_zero.mpr ne)]; ring

theorem peak_curvature_positive {M r : ℝ} (hM : 0≤M) (hr : 0<r) :
    0<tipPeakCurvature M r := by
  have P := capDepth_positive (M:=M) hr
  exact div_pos (sub_pos.mpr (depth_branch_exterior hM hr ⟨P,le_rfl⟩)) (mul_pos (by norm_num) P)

theorem peak_dimensionless_response {M r : ℝ} (hr : 0<r) :
    2*capDepth M r*tipPeakCurvature M r=1-M*(capDepth M r)^3 := by
  unfold tipPeakCurvature; field_simp [(capDepth_positive (M:=M) hr).ne']

theorem curvature_thermometry {M r R K : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R)
    (data : Tendsto (fun d=>(capDepth M r-actualContactDepth M r R d)/(d-tipRadiusThreshold M r R)^2)
      (𝓝[≠] (tipRadiusThreshold M r R)) (𝓝 K)) :
    M=curvatureMass (capDepth M r) K ∧ 0<K ∧ 2*capDepth M r*K≤1 := by
  have e : K=tipPeakCurvature M r := tendsto_nhds_unique data (boundary_contact_depth_curvature hM hr rR)
  rw [e]
  have P := capDepth_positive (M:=M) hr
  have E := peak_dimensionless_response (M:=M) hr
  refine ⟨?_,peak_curvature_positive hM hr,?_⟩
  · unfold curvatureMass; rw [E]; field_simp [P.ne']; ring
  · rw [E]; linarith only [mul_nonneg hM (pow_nonneg P.le 3)]

theorem vacuum_tip_threshold {r R : ℝ} (hr : 0<r) (rR : r<R) :
    tipRadiusThreshold 0 r R=sqrt (R^2-r^2) ∧ tipPeakCurvature 0 r=1/(2*r) := by
  constructor
  · unfold tipRadiusThreshold; rw [vacuum_capDepth]; exact vacuum_transverse_extent (hr.trans rR) ⟨hr,rR.le⟩
  · simp [tipPeakCurvature,vacuum_capDepth]

#print axioms actualDepth_peak_derivative
#print axioms curvature_thermometry
end AdS4CFT3.DiskThermal.BlackBrane
