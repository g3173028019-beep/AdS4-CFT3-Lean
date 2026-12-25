import AdS4CFT3.DiskBlackBraneAngularMetric

/-!
# Nonaxisymmetric global minimality in the exterior star-graph class

Each azimuthal meridian is an unconstrained competitor for the radial
variational problem. The angular part of the full determinant is
nonnegative, so integrating *actual nonaxisymmetric* areas proves a
global result. The theorem does not assert every immersed surface,
surface of different topology, or surface crossing the horizon is such
a polar graph. At no point is the competitor assumed to be extremal.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

/-- The polar coordinate seams are closed and the cap point is common.
Only integrability, not bounded slope at the axis or UV boundary, is
required of the per-ray area. -/
structure AzimuthalGraph (m : ℝ) (u p h : ℝ→ℝ→ℝ) : Prop where
  meridian : ∀φ∈Icc 0 (2*π), ExteriorGraph m (u φ) (p φ)
  azimuthDerivative : ∀φ∈Ioo 0 (2*π), ∀t∈Ioo 0 1, HasDerivAt (fun α=>u α t) (h φ t) φ
  seam : EqOn (u 0) (u (2*π)) (Icc 0 1)
  cap : ∀φ∈Icc 0 (2*π),u φ 1=u 0 1
  finiteRay : ∀φ∈Icc 0 (2*π), IntervalIntegrable (polarExcess m (u φ) (p φ) (h φ)) volume 0 1
  finiteTotal : IntervalIntegrable (azimuthArea m u p h) volume 0 (2*π)

theorem ray_area_lower {m φ : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (hf : φ∈Icc 0 (2*π)) : onShellArea m≤azimuthArea m u p h φ :=
  ((physical_free_minimum hm (T.meridian φ hf)).1).trans (radial_average_lower (T.meridian φ hf) (T.finiteRay φ hf))

theorem azimuthal_least_area {m : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h) :
    2*π*onShellArea m≤starArea m u p h := by
  have I := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity)
    (f:=fun _=>onShellArea m) intervalIntegrable_const T.finiteTotal (fun φ hf=>ray_area_lower hm T hf)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,starArea] using I

theorem azimuthal_rigidity {m : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (C : ContinuousOn (azimuthArea m u p h) (Icc 0 (2*π))) (eq : 2*π*onShellArea m=starArea m u p h) :
    ∀φ∈Icc 0 (2*π), EqOn (physicalDisk m).1 (u φ) (Icc 0 1) ∧ EqOn (physicalDisk m).2 (p φ) (Ioo 0 1) := by
  intro φ hφ
  have L := ray_area_lower hm T hφ
  have A : onShellArea m=azimuthArea m u p h φ := by
    apply le_antisymm L; by_contra hn
    have W := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f:=fun _=>onShellArea m) (show (0:ℝ)<2*π by positivity) continuousOn_const C
      (fun y hy=>ray_area_lower hm T (Ioc_subset_Icc_self hy)) ⟨φ,hφ,lt_of_not_ge hn⟩
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at W
    exact W.ne eq
  have V := T.meridian φ hφ
  exact (physical_free_minimum hm V).2 (le_antisymm (physical_free_minimum hm V).1
    ((radial_average_lower V (T.finiteRay φ hφ)).trans_eq A.symm))

theorem azimuthal_slope_vanishes {m : ℝ} (hm : 0≤m) {u p h : ℝ→ℝ→ℝ} (T : AzimuthalGraph m u p h)
    (C : ContinuousOn (azimuthArea m u p h) (Icc 0 (2*π))) (eq : 2*π*onShellArea m=starArea m u p h)
    {φ t : ℝ} (hφ : φ∈Ioo 0 (2*π)) (ht : t∈Ioo (0:ℝ) 1) : h φ t=0 := by
  have U := azimuthal_rigidity hm T C eq
  have J : HasDerivAt (fun α=>u α t) 0 φ := (hasDerivAt_const φ ((physicalDisk m).1 t)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with y hy
    exact ((U y (Ioo_subset_Icc_self hy)).1 (Ioo_subset_Icc_self ht)).symm)
  exact (T.azimuthDerivative φ hφ t ht).unique J

theorem symmetric_area {m : ℝ} (hm : 0≤m) (φ : ℝ) :
    azimuthArea m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0) φ=onShellArea m := by
  rw [←physical_disk_area hm]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact (polar_excess_eq_iff ht ((physical_disk_regular hm).exterior t (Ioo_subset_Ioc_self ht))).2 rfl

/-- The lower bound is attained by an actual star graph at every mass,
including the vacuum, and is not merely an unattained bound. -/
theorem symmetric_graph_admissible {m : ℝ} (hm : 0≤m) :
    AzimuthalGraph m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0) := by
  refine ⟨fun _ _=>ExteriorGraph.of_extremal (physical_disk_regular hm) hm,
    fun φ _ t _=>hasDerivAt_const φ _,fun _ _=>rfl,fun _ _=>rfl,?_,?_⟩
  · intro φ hφ
    apply (intervalIntegrable_congr_uIoo (f:=excessDensity m (physicalDisk m).1 (physicalDisk m).2) ?_).mp
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (excess_cont (physical_disk_regular hm) hm).integrableOn_Icc
    · rw [uIoo_of_le zero_le_one]; intro t ht
      exact ((polar_excess_eq_iff ht ((physical_disk_regular hm).exterior t (Ioo_subset_Ioc_self ht))).2 rfl).symm
  · have E : azimuthArea m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0)=(fun _=>onShellArea m) :=
      funext (symmetric_area hm)
    rw [E]; exact intervalIntegrable_const

theorem symmetric_graph_attains {m : ℝ} (hm : 0≤m) :
    starArea m (fun _=>(physicalDisk m).1) (fun _=>(physicalDisk m).2) (fun _ _=>0)=2*π*onShellArea m := by
  unfold starArea
  simp only [symmetric_area hm,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

#print axioms azimuthal_least_area
#print axioms azimuthal_rigidity
#print axioms symmetric_graph_attains
end AdS4CFT3.DiskThermal.BlackBrane
