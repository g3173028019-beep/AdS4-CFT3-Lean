import AdS4CFT3.DiskBlackBraneDeepestRimPoint
import AdS4CFT3.DiskBlackBraneVerticalProjection

/-!
# Equal-radius boundary disks: the exact deepest intersection at every temperature

With equal radii and center spacing d, reflection symmetry forces the
whole intersection curve to lie in the perpendicular bisector plane.
At every compact depth it consists of the two explicit branches given
below. Its deepest point is the actual RT altitude above d/2, so its
response to changing the boundary spacing is the reciprocal meridional
slope and is strictly negative. This sector is not covered by the strict
radius comparison for unequal disks.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskThermal.BlackBrane

def equalDiskContactDepth (M R d : ℝ) := properAltitude M R (d/2)
def equalDiskChordHalfWidth (M R d z : ℝ) := sqrt ((transverseExtent M R z)^2-(d/2)^2)

theorem equalDisk_halfspacing {R d : ℝ} (dp : 0<d) (overlap : d<2*R) : d/2∈Ioo (0:ℝ) R :=
  ⟨by linarith,by linarith⟩

theorem equalDisk_exact_depth {M R d : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (overlap : d<2*R) :
    equalDiskContactDepth M R d∈Ioo (0:ℝ) (capDepth M R) ∧
      transverseExtent M R (equalDiskContactDepth M R d)=d/2 := by
  have I := equalDisk_halfspacing dp overlap
  exact ⟨properAltitude_inside hM hr I,(properAltitude_spec hM hr (Ioo_subset_Icc_self I)).2⟩

theorem equalDisk_bisector {M R d z x y : ℝ} (dp : 0<d) :
    thermalCommonRim M R R d z x y ↔ x=d/2 ∧ y^2=(transverseExtent M R z)^2-(d/2)^2 := by
  constructor
  · intro P
    have X := commonRim_abscissa dp P
    have E : x=d/2 := by rw [X]; unfold chordAbscissa; field_simp [dp.ne']; ring
    exact ⟨E,by rw [E] at P; nlinarith only [P.1]⟩
  · rintro ⟨rfl,E⟩
    exact ⟨by linarith only [E],by nlinarith only [E]⟩

theorem equalDisk_chord_segments {M R d z : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (od : d<2*R)
    (hz : z∈Icc (0:ℝ) (capDepth M R)) (before : z<equalDiskContactDepth M R d) :
    0<equalDiskChordHalfWidth M R d z ∧
    ∀ x y,thermalCommonRim M R R d z x y ↔
      x=d/2 ∧ (y=equalDiskChordHalfWidth M R d z ∨ y= -(equalDiskChordHalfWidth M R d z)) := by
  obtain ⟨T,E⟩ := equalDisk_exact_depth hM hr dp od
  have P := (transverseExtent_decreasing hM hr hz (Ioo_subset_Icc_self T) before).trans_eq' E
  have K : 0<(transverseExtent M R z)^2-(d/2)^2 := sub_pos.mpr (pow_lt_pow_left₀ P (by positivity) (by norm_num))
  refine ⟨sqrt_pos.mpr K,?_⟩
  intro x y
  rw [equalDisk_bisector dp]
  apply and_congr_right; intro _
  unfold equalDiskChordHalfWidth
  exact (iff_of_eq (congrArg (fun q=>y^2=q) (sq_sqrt K.le).symm)).trans sq_eq_sq_iff_eq_or_eq_neg

theorem equalDisk_deepest_point {M R d : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (od : d<2*R) (x y : ℝ) :
    thermalCommonRim M R R d (equalDiskContactDepth M R d) x y ↔ x=d/2 ∧ y=0 := by
  rw [equalDisk_bisector dp,(equalDisk_exact_depth hM hr dp od).2,sub_self,pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)]

theorem equalDisk_no_deeper_intersection {M R d z : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (od : d<2*R)
    (hz : z∈Icc (0:ℝ) (capDepth M R)) (afterDepth : equalDiskContactDepth M R d<z) :
    ¬∃x y,thermalCommonRim M R R d z x y := by
  obtain ⟨T,E⟩ := equalDisk_exact_depth hM hr dp od
  have L := (transverseExtent_decreasing hM hr (Ioo_subset_Icc_self T) hz afterDepth).trans_eq E
  have nonneg := transverseExtent_nonnegative hM hr ⟨T.1.trans afterDepth,hz.2⟩
  have K := pow_lt_pow_left₀ L nonneg (n:=2) (by norm_num)
  rintro ⟨x,y,H⟩
  have S := ((equalDisk_bisector dp).mp H).2
  nlinarith only [K,S,sq_nonneg y]

theorem equalDisk_contact_spacing_derivative {M R d : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (od : d<2*R) :
    HasDerivAt (equalDiskContactDepth M R) ((transverseSlope M R (equalDiskContactDepth M R d))⁻¹/2) d := by
  have h := (properAltitude_d hM hr (equalDisk_halfspacing dp od)).comp d ((hasDerivAt_id d).div_const 2)
  change HasDerivAt (properAltitude M R ∘ fun x:ℝ=>id x/2) ((transverseSlope M R (properAltitude M R (d/2)))⁻¹/2) d
  convert h using 1 <;> ring

theorem equalDisk_contact_derivative_negative {M R d : ℝ} (hM : 0≤M) (hr : 0<R) (dp : 0<d) (od : d<2*R) :
    deriv (equalDiskContactDepth M R) d<0 := by
  rw [(equalDisk_contact_spacing_derivative hM hr dp od).deriv]
  exact div_neg_of_neg_of_pos (inv_lt_zero.mpr (transverseSlope_neg hM hr (equalDisk_exact_depth hM hr dp od).1)) (by norm_num)

theorem equalDisk_vacuum_contact {R d : ℝ} (hr : 0<R) (dp : 0<d) (od : d<2*R) :
    equalDiskContactDepth 0 R d=sqrt (R^2-(d/2)^2) := by
  obtain ⟨T,E⟩ := equalDisk_exact_depth (M:=0) le_rfl hr dp od
  rw [vacuum_capDepth] at T
  have sq := vacuum_transverse_square hr (Ioo_subset_Ioc_self T)
  rw [E] at sq
  rw [←sqrt_sq T.1.le]
  congr 1; linarith

#print axioms equalDisk_deepest_point
#print axioms equalDisk_contact_spacing_derivative
#print axioms equalDisk_vacuum_contact
end AdS4CFT3.DiskThermal.BlackBrane
