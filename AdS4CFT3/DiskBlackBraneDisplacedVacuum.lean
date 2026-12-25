import AdS4CFT3.DiskBlackBraneHorizontalSections

/-!
# Fully displaced vacuum disks, including boundary-tangent circles

The fixed-depth radius of the actual zero-mass leaf is √(R²−z²).
The difference in transverse radii is strictly larger than the
boundary-radius gap at any nonzero common depth, including the inner
tip. Consequently two nonconcentric nested boundary disks remain
nested in the bulk; even boundary-tangent circles become strictly
separated below the conformal boundary.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem vacuum_diskHeight {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : diskHeight 0 t=t := by
  have E := (vacuum_rigidity (physical_disk_regular (le_refl 0))).1 ht
  simp only [diskHeight,E,exp_zero,one_mul]

theorem vacuum_capDepth (R : ℝ) : capDepth 0 R=R := by
  simp only [capDepth,zero_mul,vacuum_diskHeight (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩),mul_one]

theorem vacuum_cut_parameter {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) : physicalCutParameter 0 t=t := by
  simpa only [vacuum_diskHeight (Ioc_subset_Icc_self ht)] using cutParameter_inverse (le_refl (0:ℝ)) ht

theorem vacuum_transverse_square {R z : ℝ} (hR : 0<R) (hz : z∈Ioc (0:ℝ) R) :
    (transverseExtent 0 R z)^2=R^2-z^2 := by
  have t : z/R∈Ioc (0:ℝ) 1 := ⟨div_pos hz.1 hR,(div_le_one hR).mpr hz.2⟩
  have E := (vacuum_rigidity (physical_disk_regular (le_refl 0))).1 (Ioc_subset_Icc_self t)
  have g : 0≤ang (z/R) := by unfold ang; exact sub_nonneg.mpr (pow_le_one₀ t.1.le t.2)
  simp only [transverseExtent,radiusAtDepth,zero_mul,vacuum_cut_parameter t,cylinderRadius,E,exp_zero,one_mul,mul_pow,sq_sqrt g]
  unfold ang; field_simp [hR.ne'] <;> ring

theorem vacuum_transverse_extent {R z : ℝ} (hR : 0<R) (hz : z∈Ioc (0:ℝ) R) :
    transverseExtent 0 R z=sqrt (R^2-z^2) := by
  have p := transverseExtent_nonnegative (M:=0) le_rfl hR (show z∈Ioc (0:ℝ) (capDepth 0 R) from by simpa only [vacuum_capDepth] using hz)
  rw [←vacuum_transverse_square hR hz,sqrt_sq p]

theorem vacuum_transverse_shrinks {R z : ℝ} (hR : 0<R) (hz : z∈Ioc (0:ℝ) R) :
    transverseExtent 0 R z<R := by
  have S := vacuum_transverse_square hR hz
  by_contra n
  have W := pow_le_pow_left₀ hR.le (le_of_not_gt n) 2
  nlinarith only [W,S,sq_pos_of_pos hz.1]

theorem vacuum_transverse_gap {r R z : ℝ} (hr : 0<r) (rR : r<R) (hz : z∈Ioc (0:ℝ) r) :
    R-r<transverseExtent 0 R z-transverseExtent 0 r z := by
  have zR : z∈Ioc (0:ℝ) R := ⟨hz.1,hz.2.trans rR.le⟩
  have a := vacuum_transverse_square hr hz
  have b := vacuum_transverse_square (hr.trans rR) zR
  have h := vacuum_transverse_shrinks hr hz
  have k := vacuum_transverse_shrinks (hr.trans rR) zR
  have D := mul_lt_mul_of_pos_left (add_lt_add k h) (sub_pos.mpr rR)
  have positive := transverseExtent_nonnegative (M:=0) le_rfl hr (show z∈Ioc (0:ℝ) (capDepth 0 r) from by simpa only [vacuum_capDepth] using hz)
  have w := transverse_extent_order (M:=0) le_rfl hr rR (show z∈Ioc (0:ℝ) (capDepth 0 r) from by simpa only [vacuum_capDepth] using hz)
  exact lt_of_mul_lt_mul_right (show (R-r)*(transverseExtent 0 R z+transverseExtent 0 r z)<
      (transverseExtent 0 R z-transverseExtent 0 r z)*(transverseExtent 0 R z+transverseExtent 0 r z) by nlinarith only [D,a,b]) (by linarith)

/-- A circular horizontal section with its center restored. A Euclidean
boundary plane is an instance. The inclusion uses only its distance
triangle inequality and so is valid for every metric-space realization. -/
def centeredSection {X : Type*} [PseudoMetricSpace X] (M R z : ℝ) (c : X) : Set X :=
  {x | dist x c≤transverseExtent M R z}

theorem vacuum_displaced_section_interior {X : Type*} [PseudoMetricSpace X] {r R z : ℝ} {c C : X}
    (hr : 0<r) (rR : r<R) (nested : dist c C≤R-r) (hz : z∈Ioc (0:ℝ) r) :
    centeredSection 0 r z c⊆Metric.ball C (transverseExtent 0 R z) := by
  intro x hx
  have H := dist_triangle x c C
  have D := vacuum_transverse_gap hr rR hz
  change dist x c≤transverseExtent 0 r z at hx
  exact Metric.mem_ball.mpr (by linarith only [H,hx,nested,D])

#print axioms vacuum_transverse_gap
#print axioms vacuum_displaced_section_interior
end AdS4CFT3.DiskThermal.BlackBrane
