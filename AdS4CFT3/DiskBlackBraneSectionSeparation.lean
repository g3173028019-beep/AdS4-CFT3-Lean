import AdS4CFT3.DiskBlackBraneFullDisplacement

/-!
# Exterior disks separate and overlap circles have at most one last contact

Discrete kinematics of a pair of circular RT leaves is governed by the sum
and difference of their same-depth radii. The latter increases for nested
sizes, and the former decreases, *including their cap endpoint*. Thus an
externally tangent pair at infinity immediately separates, and neither
internal containment nor external separation can be lost upon going
deeper. This requires no small-mass or small-displacement expansion.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem transverseSlope_neg {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioo (0:ℝ) (capDepth M R)) :
    transverseSlope M R z<0 :=
  cylinderSlope_negative (physical_disk_regular (mul_nonneg hM (pow_nonneg hr.le 3)))
    (mul_nonneg hM (pow_nonneg hr.le 3)) (rayAtDepth_interior hM hr hz)

theorem transverseExtent_decreasing {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    StrictAntiOn (transverseExtent M R) (Icc 0 (capDepth M R)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (transverseExtent_closed_cont hM hr)
  intro z hz; rw [interior_Icc] at hz
  rw [(fixedDepth_dimension_derivative hM hr hz).deriv]
  exact transverseSlope_neg hM hr hz

theorem transverseExtent_lt_boundary {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (hz : z∈Ioc (0:ℝ) (capDepth M R)) :
    transverseExtent M R z<R := by
  simpa only [transverseExtent_zero hM hr] using transverseExtent_decreasing hM hr
    (show (0:ℝ)∈Icc 0 (capDepth M R) from ⟨le_rfl,(capDepth_positive hr).le⟩)
    (Ioc_subset_Icc_self hz) hz.1

def contactGap (M r R z : ℝ) := transverseExtent M R z-transverseExtent M r z
def contactSum (M r R z : ℝ) := transverseExtent M R z+transverseExtent M r z
def tipRadiusThreshold (M r R : ℝ) := transverseExtent M R (capDepth M r)

theorem contactGap_cont {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    ContinuousOn (contactGap M r R) (Icc 0 (capDepth M r)) :=
  ((transverseExtent_closed_cont hM (hr.trans rR)).mono (Icc_subset_Icc_right (capDepth_strict hM hr rR).le)).sub
    (transverseExtent_closed_cont hM hr)

theorem contactSum_cont {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    ContinuousOn (contactSum M r R) (Icc 0 (capDepth M r)) :=
  ((transverseExtent_closed_cont hM (hr.trans rR)).mono (Icc_subset_Icc_right (capDepth_strict hM hr rR).le)).add
    (transverseExtent_closed_cont hM hr)

theorem contactSum_decreasing {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    StrictAntiOn (contactSum M r R) (Icc 0 (capDepth M r)) := by
  intro a ha b hb lt
  have I : Icc (0:ℝ) (capDepth M r)⊆Icc 0 (capDepth M R) := Icc_subset_Icc_right (capDepth_strict hM hr rR).le
  exact add_lt_add (transverseExtent_decreasing hM (hr.trans rR) (I ha) (I hb) lt)
    (transverseExtent_decreasing hM hr ha hb lt)

theorem contact_boundary_and_tip {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    contactGap M r R 0=R-r ∧ contactSum M r R 0=R+r ∧
    contactGap M r R (capDepth M r)=tipRadiusThreshold M r R ∧
    contactSum M r R (capDepth M r)=tipRadiusThreshold M r R := by
  simp [contactGap,contactSum,tipRadiusThreshold,transverseExtent_zero hM hr,
    transverseExtent_zero hM (hr.trans rR),transverseExtent_tip hM hr]

theorem tipRadiusThreshold_bounds {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    R-r<tipRadiusThreshold M r R ∧ tipRadiusThreshold M r R<R := by
  have hi : capDepth M r∈Ioc (0:ℝ) (capDepth M r) := ⟨capDepth_positive hr,le_rfl⟩
  have s := thermal_gap_strict hM hr rR hi
  rw [transverseExtent_tip hM hr,sub_zero] at s
  exact ⟨s,transverseExtent_lt_boundary hM (hr.trans rR) ⟨hi.1,(capDepth_strict hM hr rR).le⟩⟩

theorem thermal_external_sections_disjoint {X : Type*} [PseudoMetricSpace X] {c C : X} {M r R z : ℝ}
    (hM : 0≤M) (hr : 0<r) (hR : 0<R) (outside : r+R≤dist c C)
    (hz : z∈Ioc (0:ℝ) (capDepth M r)) (hZ : z∈Ioc (0:ℝ) (capDepth M R)) :
    Disjoint (centeredSection M r z c) (centeredSection M R z C) := by
  apply Set.disjoint_left.mpr
  intro x a b
  change dist x c≤transverseExtent M r z at a
  change dist x C≤transverseExtent M R z at b
  have D := dist_triangle c x C; rw [dist_comm c x] at D
  linarith only [D,a,b,outside,transverseExtent_lt_boundary hM hr hz,transverseExtent_lt_boundary hM hR hZ]

theorem translated_wedge_external_contact {X : Type*} [PseudoMetricSpace X] {c C : X} {M r R : ℝ}
    (hM : 0≤M) (hr : 0<r) (hR : 0<R) (outside : r+R≤dist c C) {q : X×ℝ}
    (a : q∈translatedWedge M r c) (b : q∈translatedWedge M R C) : q.2=0 := by
  rcases eq_or_lt_of_le a.1.1 with e|p
  · exact e.symm
  exact False.elim (Set.disjoint_left.mp (thermal_external_sections_disjoint hM hr hR outside
    ⟨p,a.1.2⟩ ⟨p,b.1.2⟩) a.2 b.2)

#print axioms thermal_external_sections_disjoint
end AdS4CFT3.DiskThermal.BlackBrane
