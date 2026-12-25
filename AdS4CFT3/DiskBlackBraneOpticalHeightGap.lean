import AdS4CFT3.DiskBlackBraneOpticalSubcalibration

/-!
# Strict supporting lines in the dimensional optical-height coordinate

The optical height coordinate is a genuine integral, not a presumed
global inverse or a near-boundary expansion. Between any two exterior
heights its warp Bregman remainder is positive unless the heights agree.
This is the finite-displacement inequality used in non-star comparisons.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

def exteriorHeight (M : ℝ) := {x : ℝ | 0<x ∧ M*x^3<1}
def opticalHeight (M l z : ℝ) := ∫ x in l..z,opticalDensity M x
def heightRemainder (M l h z : ℝ) := 1/z^2-1/h^2-warpSlope M h*(opticalHeight M l z-opticalHeight M l h)

theorem exteriorHeight_open (M : ℝ) : IsOpen (exteriorHeight M) := by
  change IsOpen (Ioi (0:ℝ) ∩ {x:ℝ | M*x^3<1})
  exact isOpen_Ioi.inter (isOpen_lt (f:=fun x:ℝ=>M*x^3) (g:=fun _=>1) (by fun_prop) continuous_const)

theorem exteriorHeight_interval {M l z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (Z : z∈exteriorHeight M) :
    uIcc l z⊆exteriorHeight M := by
  have ord (a b : ℝ) (A : a∈exteriorHeight M) (B : b∈exteriorHeight M) : Icc a b⊆exteriorHeight M := by
    intro x hx
    exact ⟨A.1.trans_le hx.1,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.1.le.trans hx.1) hx.2 3) hM).trans_lt B.2⟩
  rcases le_total l z with e|e
  · rw [uIcc_of_le e]; exact ord l z L Z
  · rw [uIcc_of_ge e]; exact ord z l Z L

theorem opticalDensity_cont {M : ℝ} : ContinuousOn (opticalDensity M) (exteriorHeight M) := by
  intro z hz
  exact ((opticalStretch_d hz.2).continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hz.1.ne')).continuousWithinAt

theorem opticalHeight_d {M l z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (Z : z∈exteriorHeight M) :
    HasDerivAt (opticalHeight M l) (opticalDensity M z) z := by
  have C := opticalDensity_cont (M:=M)
  exact intervalIntegral.integral_hasDerivAt_right ((C.mono (exteriorHeight_interval hM L Z)).intervalIntegrable)
    (C.stronglyMeasurableAtFilter (exteriorHeight_open M) z Z) (C.continuousAt ((exteriorHeight_open M).mem_nhds Z))

theorem conformalWeight_d {M z : ℝ} (Z : z∈exteriorHeight M) :
    HasDerivAt (fun x:ℝ=>1/x^2) (opticalDensity M z*warpSlope M z) z := by
  apply ((hasDerivAt_const z (1:ℝ)).fun_div ((hasDerivAt_id' z).fun_pow 2) (pow_ne_zero _ Z.1.ne')).congr_deriv
  unfold opticalDensity warpSlope
  field_simp [Z.1.ne',(opticalStretch_pos Z.2).ne'] <;> ring

theorem heightRemainder_d {M l h z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (Z : z∈exteriorHeight M) :
    HasDerivAt (heightRemainder M l h) (opticalDensity M z*(warpSlope M z-warpSlope M h)) z := by
  apply (((conformalWeight_d Z).sub_const _).fun_sub (((opticalHeight_d hM L Z).sub_const _).const_mul _)).congr_deriv; ring

theorem heightRemainder_self (M l h : ℝ) : heightRemainder M l h h=0 := by simp [heightRemainder]

theorem heightRemainder_strict {M l h z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (H : h∈exteriorHeight M)
    (Z : z∈exteriorHeight M) (neq : z≠h) : 0<heightRemainder M l h z := by
  have C (x : ℝ) (I : x∈uIcc h z) := heightRemainder_d (h:=h) hM L (exteriorHeight_interval hM H Z I)
  rw [←heightRemainder_self M l h]
  rcases lt_or_gt_of_ne neq with less|more
  · have J : StrictAntiOn (heightRemainder M l h) (Icc z h) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx=>(C x (by rwa [uIcc_of_ge less.le])).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx
      have I : x∈uIcc h z := by rw [uIcc_of_ge less.le]; exact Ioo_subset_Icc_self hx
      have E := exteriorHeight_interval hM H Z I
      rw [(C x I).deriv]
      exact mul_neg_of_pos_of_neg (opticalDensity_pos E.1 E.2) (sub_neg.mpr (warpSlope_lt hM E.1 hx.2 H.2))
    exact J ⟨le_rfl,less.le⟩ ⟨less.le,le_rfl⟩ less
  · have J : StrictMonoOn (heightRemainder M l h) (Icc h z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx=>(C x (by rwa [uIcc_of_le more.le])).continuousAt.continuousWithinAt)
      intro x hx; rw [interior_Icc] at hx
      have I : x∈uIcc h z := by rw [uIcc_of_le more.le]; exact Ioo_subset_Icc_self hx
      have E := exteriorHeight_interval hM H Z I
      rw [(C x I).deriv]
      exact mul_pos (opticalDensity_pos E.1 E.2) (sub_pos.mpr (warpSlope_lt hM H.1 hx.1 E.2))
    exact J ⟨le_rfl,more.le⟩ ⟨more.le,le_rfl⟩ more

theorem heightRemainder_nonneg {M l h z : ℝ} (hM : 0≤M) (L : l∈exteriorHeight M) (H : h∈exteriorHeight M)
    (Z : z∈exteriorHeight M) : 0≤heightRemainder M l h z := by
  rcases eq_or_ne z h with e|e
  · subst z; rw [heightRemainder_self]
  · exact (heightRemainder_strict hM L H Z e).le

#print axioms heightRemainder_strict
end AdS4CFT3.DiskThermal.BlackBrane
