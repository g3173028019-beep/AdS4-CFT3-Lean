import AdS4CFT3.AnnularRTMeridian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular waist coordinate for the concentric AdS₄ annulus

The polar sine t ceases to be a good global parameter exactly at the
turn. Put t=a sin s, 0≤s≤π, where 0<a<1 is the maximal sine. The new
log-radius speed is finite and positive through the waist; no
improper endpoint matching of two infinite derivatives is needed.
The half-width is the integral of this speed from 0 to π/2.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def zeta (a s : ℝ) := a*sin s
def gapA (a s : ℝ) := 1-a^2*sin s^2
def gapB (a s : ℝ) := 1+ang a*sin s^2
def waistSpeed (a s : ℝ) := a*sqrt (ang a)*sin s^2/(sqrt (gapA a s)*sqrt (gapB a s))
def halfWidth (a : ℝ) := ∫s in 0..π/2,waistSpeed a s
def profile (a u s : ℝ) := u+∫x in 0..s,waistSpeed a x

theorem sin_sq_le (s : ℝ) : sin s^2≤1 := by nlinarith only [sin_sq_add_cos_sq s,sq_nonneg (cos s)]

theorem ang_nonneg {a : ℝ} (h : a∈Icc (0:ℝ) 1) : 0≤ang a := sub_nonneg.mpr (pow_le_one₀ h.1 h.2)
theorem gapA_dominates {a : ℝ} (ha : a∈Icc (0:ℝ) 1) (s : ℝ) : ang a≤gapA a s := by
  unfold ang gapA
  nlinarith only [mul_le_mul_of_nonneg_left (sin_sq_le s) (sq_nonneg a)]
theorem gapB_one {a : ℝ} (ha : a∈Icc (0:ℝ) 1) (s : ℝ) : 1≤gapB a s :=
  le_add_of_nonneg_right (mul_nonneg (ang_nonneg ha) (sq_nonneg _))

theorem waistSpeed_cont {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) : Continuous (waistSpeed a) := by
  unfold waistSpeed gapA gapB
  apply (continuous_const.mul (continuous_sin.pow 2)).div
    (((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).sqrt).mul ((continuous_const.add (continuous_const.mul (continuous_sin.pow 2))).sqrt))
  intro s; exact (mul_pos (sqrt_pos.mpr ((ang_pos ha).trans_le (gapA_dominates (Ioo_subset_Icc_self ha) s)))
    (sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self ha) s)))).ne'

theorem waistSpeed_nonneg {a : ℝ} (ha : 0≤a) (s : ℝ) : 0≤waistSpeed a s := by
  unfold waistSpeed; positivity

theorem waistSpeed_pos {a s : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) π) : 0<waistSpeed a s := by
  unfold waistSpeed
  exact div_pos (mul_pos (mul_pos ha.1 (sqrt_pos.mpr (ang_pos ha))) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hs.1 hs.2)))
    (mul_pos (sqrt_pos.mpr ((ang_pos ha).trans_le (gapA_dominates (Ioo_subset_Icc_self ha) s)))
      (sqrt_pos.mpr (zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self ha) s))))

theorem waistSpeed_reflection (a s : ℝ) : waistSpeed a (π-s)=waistSpeed a s := by simp [waistSpeed,gapA,gapB,sin_pi_sub]

theorem waistSpeed_at_turn {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) :
    waistSpeed a (π/2)=a/sqrt (2-a^2) := by
  simp only [waistSpeed,gapA,gapB,sin_pi_div_two,one_pow,mul_one]
  change a*sqrt (ang a)/(sqrt (ang a)*sqrt (1+ang a))=_
  rw [show 1+ang a=2-a^2 by unfold ang; ring]
  field_simp [(sqrt_pos.mpr (ang_pos ha)).ne']

theorem halfWidth_positive {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) : 0<halfWidth a := by
  have h : (0:ℝ)<π/2 := by positivity
  apply intervalIntegral.integral_pos h (waistSpeed_cont ha).continuousOn
    (fun s _=>waistSpeed_nonneg ha.1.le s)
  exact ⟨π/2,⟨h.le,le_rfl⟩,waistSpeed_pos ha ⟨h,by linarith only [pi_pos]⟩⟩

theorem profile_d {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) (u s : ℝ) :
    HasDerivAt (profile a u) (waistSpeed a s) s := by
  have C := waistSpeed_cont ha
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _) C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add u

theorem boundary_scale_and_waist (a u : ℝ) : profile a u 0=u ∧ profile a u (π/2)=u+halfWidth a := by
  simp [profile,halfWidth]

#print axioms profile_d
end AdS4CFT3.AnnularRT
