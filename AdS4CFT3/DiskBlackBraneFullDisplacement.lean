import AdS4CFT3.DiskBlackBraneFixedDepthStationarity
import AdS4CFT3.DiskBlackBraneDepthClosure
import AdS4CFT3.DiskBlackBraneDisplacementBarrier
import AdS4CFT3.DiskBlackBraneDisplacedVacuum

/-!
# Off-center entanglement-wedge nesting for thermal disks in planar AdS₄

The black brane is translation invariant in the transverse boundary plane.
All finite-temperature inputs to the meridional comparison are proved for
its actual RT disks. No extra fixed-depth Euler premise, infinitesimal
displacement, small temperature, or nonzero boundary clearance is required.
The result is strict in the bulk even for boundary-internally tangent rims.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem actual_cylinder_pair {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    CylinderPair M (capDepth M r) (transverseExtent M r) (transverseSlope M r)
      (transverseExtent M R) (transverseSlope M R) := by
  have hR := hr.trans rR
  have ord := capDepth_strict hM hr rR
  have ext {z : ℝ} (hz : z∈Ioo (0:ℝ) (capDepth M r)) : z∈Ioo (0:ℝ) (capDepth M R) :=
    ⟨hz.1,hz.2.trans ord⟩
  refine ⟨capDepth_positive hr,transverseExtent_closed_cont hM hr,
    (transverseExtent_closed_cont hM hR).mono (Icc_subset_Icc_right ord.le),
    fun z hz=>⟨transverseExtent_pos hM hr hz,transverse_extent_order hM hr rR (Ioo_subset_Ioc_self hz)⟩,
    fun z hz=>depth_branch_exterior hM hr (Ioo_subset_Ioc_self hz),
    fun z hz=>fixedDepth_dimension_derivative hM hr hz,
    fun z hz=>fixedDepth_dimension_derivative hM hR (ext hz),
    fun z hz=>physical_depth_euler hM hr hz,fun z hz=>physical_depth_euler hM hR (ext hz),?_⟩
  intro a ha
  have W : ∀ᶠ b in 𝓝[<] (capDepth M r),b∈Ioo a (capDepth M r) := Ioo_mem_nhdsLT ha.2
  obtain ⟨b,hb,L⟩ := (Filter.Eventually.and W (actual_terminal_tilt_order hM hr rR)).exists
  exact ⟨b,hb,L⟩

theorem thermal_tilt_order {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (hz : z∈Ioo (0:ℝ) (capDepth M r)) :
    transverseSlope M r z<transverseSlope M R z :=
  (actual_cylinder_pair hM hr rR).slopeOrder hz

theorem thermal_gap_grows {M r R : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) :
    StrictMonoOn (fun z=>transverseExtent M R z-transverseExtent M r z) (Icc 0 (capDepth M r)) :=
  (actual_cylinder_pair hM hr rR).gapStrictMono

theorem thermal_gap_strict {M r R z : ℝ} (hM : 0≤M) (hr : 0<r) (rR : r<R) (hz : z∈Ioc (0:ℝ) (capDepth M r)) :
    R-r<transverseExtent M R z-transverseExtent M r z := by
  simpa only [transverseExtent_zero hM hr,transverseExtent_zero hM (hr.trans rR)] using
    thermal_gap_grows hM hr rR (show (0:ℝ)∈Icc 0 (capDepth M r) from ⟨le_rfl,(capDepth_positive hr).le⟩)
      (Ioc_subset_Icc_self hz) hz.1

theorem thermal_displaced_section_interior {X : Type*} [PseudoMetricSpace X] {M r R z : ℝ} {c C : X}
    (hM : 0≤M) (hr : 0<r) (rR : r<R) (nested : dist c C≤R-r) (hz : z∈Ioc (0:ℝ) (capDepth M r)) :
    centeredSection M r z c⊆Metric.ball C (transverseExtent M R z) := by
  apply (actual_cylinder_pair hM hr rR).displaced_sections _ hz
  rwa [transverseExtent_zero hM hr,transverseExtent_zero hM (hr.trans rR)]

def translatedWedge {X : Type*} [PseudoMetricSpace X] (M R : ℝ) (c : X) : Set (X×ℝ) :=
  {q | q.2∈Icc 0 (capDepth M R) ∧ q.1∈centeredSection M R q.2 c}

theorem translated_wedge_nesting {X : Type*} [PseudoMetricSpace X] {M r R : ℝ} {c C : X}
    (hM : 0≤M) (hr : 0<r) (rR : r<R) (nested : dist c C≤R-r) :
    translatedWedge M r c⊆translatedWedge M R C := by
  rintro ⟨x,z⟩ ⟨d,w⟩
  have hz : z∈Icc (0:ℝ) (capDepth M r) := d
  refine ⟨⟨hz.1,hz.2.trans (capDepth_strict hM hr rR).le⟩,?_⟩
  rcases eq_or_lt_of_le hz.1 with e|p
  · subst z
    change dist x c≤transverseExtent M r 0 at w
    change dist x C≤transverseExtent M R 0
    rw [transverseExtent_zero hM hr] at w
    rw [transverseExtent_zero hM (hr.trans rR)]
    linarith only [dist_triangle x c C,w,nested]
  · exact Metric.ball_subset_closedBall (thermal_displaced_section_interior hM hr rR nested ⟨p,hz.2⟩ w)

theorem translated_wedge_proper {X : Type*} [PseudoMetricSpace X] {M r R : ℝ} {c C : X}
    (hM : 0≤M) (hr : 0<r) (rR : r<R) (nested : dist c C≤R-r) :
    translatedWedge M r c ⊂ translatedWedge M R C := by
  refine (translated_wedge_nesting hM hr rR nested).ssubset_of_mem_notMem (a:=(C,capDepth M R)) ?_ ?_
  · refine ⟨⟨(capDepth_positive (hr.trans rR)).le,le_rfl⟩,?_⟩
    change dist C C≤transverseExtent M R (capDepth M R)
    rw [dist_self,transverseExtent_tip hM (hr.trans rR)]
  · intro q
    exact (capDepth_strict hM hr rR).not_ge q.1.2

#print axioms thermal_displaced_section_interior
#print axioms translated_wedge_proper
end AdS4CFT3.DiskThermal.BlackBrane
