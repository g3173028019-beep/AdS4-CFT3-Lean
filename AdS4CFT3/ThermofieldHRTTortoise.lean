import AdS4CFT3.ThermofieldHRTTurning

/-!
# Real tortoise matching through a nonextremal RN horizon

Separate the unique outer-horizon log from a regular integral. The
factor multiplying 1−z stays positive from the boundary to the
Hartman–Maldacena limiting tube, including behind the outer horizon.
Thus the same real subtraction defines Schwarzschild time on both
sides. At the turn τ=0 one has v=−R(r) on the right and u=R(r) on
the reflected left, with a bounded matching constant as r→z_m.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane.Charged

def horizonFactor (α z : ℝ) := 1+z+z^2-α*z^3
def regularPart (α z : ℝ) := (2+z-α*(1+z+z^2))/((3-α)*horizonFactor α z)
def tortoiseRegular (α z : ℝ) := ∫x in (0:ℝ)..z,regularPart α x
def tortoise (α z : ℝ) := -log (1-z)/(3-α)+tortoiseRegular α z

theorem lapse_factor (α z : ℝ) : lapse α z=(1-z)*horizonFactor α z := by unfold lapse f horizonFactor; ring

theorem outer_factor_positive {α z : ℝ} (A : 0≤α) (S : α<3) (Z : z∈Icc (0:ℝ) (maxDepth α)) :
    0<horizonFactor α z := by
  rcases lt_trichotomy z 1 with low|rfl|high
  · have H : horizonFactor α z=(1-z)*(1+2*z+3*z^2)+(3-α)*z^3 := by unfold horizonFactor; ring
    rw [H]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr low) (by nlinarith only [Z.1,sq_nonneg z])) (mul_nonneg (sub_nonneg.mpr S.le) (pow_nonneg Z.1 3))
  · simp [horizonFactor]; linarith
  · have H := radial_strict A S (show (1:ℝ)∈Icc 1 (maxDepth α) from ⟨le_rfl,(max_depth_properties A S).1.le⟩)
      (show z∈Icc 1 (maxDepth α) from ⟨high.le,Z.2⟩) high
    have U : potential α 1=0 := by simp [potential,lapse,f] <;> ring
    rw [U,potential] at H
    have negF : lapse α z<0 := by
      have h := (div_pos_iff_of_pos_right (pow_pos (zero_lt_one.trans high) 4)).mp H; linarith
    rw [lapse_factor] at negF
    exact pos_of_mul_neg_right negF (sub_nonpos.mpr high.le)

theorem outer_log_subtraction {α z : ℝ} (S : α<3) (F : 0<horizonFactor α z) (H : z≠1) :
    1/lapse α z=1/((3-α)*(1-z))+regularPart α z := by
  have K : (3-α)-horizonFactor α z=(1-z)*(2+z-α*(1+z+z^2)) := by unfold horizonFactor; ring
  unfold regularPart; rw [lapse_factor]
  field_simp [(sub_pos.mpr S).ne',F.ne',sub_ne_zero.mpr H.symm]
  linarith only [K]

theorem reg_cont_at {α z : ℝ} (A : 0≤α) (S : α<3) (Z : z∈Icc (0:ℝ) (maxDepth α)) :
    ContinuousAt (regularPart α) z := by
  unfold regularPart horizonFactor
  fun_prop (disch:=exact (mul_pos (sub_pos.mpr S) (outer_factor_positive A S Z)).ne')

theorem regular_primitive_d {α z : ℝ} (A : 0≤α) (S : α<3) (Z : z∈Icc (0:ℝ) (maxDepth α)) :
    HasDerivAt (tortoiseRegular α) (regularPart α z) z := by
  have I : IntervalIntegrable (regularPart α) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le Z.1]
    intro q Q; exact (reg_cont_at A S ⟨Q.1,Q.2.trans Z.2⟩).continuousWithinAt
  have M : Measurable (regularPart α) := by unfold regularPart horizonFactor; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right I M.aestronglyMeasurable.stronglyMeasurableAtFilter (reg_cont_at A S Z)

theorem tortoise_d {α z : ℝ} (A : 0≤α) (S : α<3) (Z : z∈Icc (0:ℝ) (maxDepth α)) (H : z≠1) :
    HasDerivAt (tortoise α) (1/lapse α z) z := by
  rw [outer_log_subtraction S (outer_factor_positive A S Z) H]
  have K := (((((hasDerivAt_id' z).const_sub 1).log (sub_ne_zero.mpr H.symm)).neg).div_const (3-α)).fun_add (regular_primitive_d A S Z)
  apply K.congr_deriv
  field_simp [(sub_pos.mpr S).ne',sub_ne_zero.mpr H.symm] <;> ring

theorem finite_matching_constant {α : ℝ} (A : 0≤α) (S : α<3) :
    Tendsto (tortoise α) (𝓝[<] (maxDepth α)) (𝓝 (tortoise α (maxDepth α))) := by
  have Z := (max_depth_properties A S).1
  exact (tortoise_d A S ⟨(zero_lt_one.trans Z).le,le_rfl⟩ Z.ne').continuousAt.continuousWithinAt

theorem boundary_clock (α : ℝ) : tortoise α 0=0 := by simp [tortoise,tortoiseRegular]

#print axioms outer_factor_positive
#print axioms finite_matching_constant
end AdS4CFT3.ThermofieldHRT
