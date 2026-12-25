import AdS4CFT3.AnnularRTDominanceWindows

/-!
# A scale-independent lower barrier at the hemisphere

The elementary function sin(s)/(1+cos(s)) is a primitive for the limiting
hemisphere density. Its normalized integral controls the annular action
uniformly in the turning parameter, including the very deep cap regime.
This converts the charged supporting-line inequality into a large-gap
exclusion without needing an unproved count of the stationary branches.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def capWeight (s : ℝ) := 1/(1+cos s)
def capPrimitive (s : ℝ) := sin s/(1+cos s)
def largeGap := π/4+1/2

theorem quarter_cos {s : ℝ} (S : s∈Icc (0:ℝ) (π/2)) : 0≤cos s :=
  cos_nonneg_of_mem_Icc ⟨by linarith only [S.1,pi_pos],S.2⟩

theorem capPrimitive_d {s : ℝ} (S : s∈Icc (0:ℝ) (π/2)) :
    HasDerivAt capPrimitive (capWeight s) s := by
  have d : 0<1+cos s := by linarith only [quarter_cos S]
  apply ((hasDerivAt_sin s).fun_div ((hasDerivAt_cos s).const_add 1) d.ne').congr_deriv
  unfold capWeight; field_simp [d.ne']; linear_combination sin_sq_add_cos_sq s

theorem hemisphere_weight_integral : (∫s in 0..π/2,capWeight s)=1 := by
  have h : (0:ℝ)≤π/2 := by positivity
  have C : ContinuousOn capWeight (uIcc 0 (π/2)) := by
    rw [uIcc_of_le h]
    exact continuousOn_const.div (continuousOn_const.add continuous_cos.continuousOn)
      (fun s S=>by change 1+cos s≠0; linarith only [quarter_cos S])
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s S=>capPrimitive_d (by rwa [uIcc_of_le h] at S)) C.intervalIntegrable
  simpa [capPrimitive] using I

theorem cap_dominates_density {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Icc (0:ℝ) (π/2)) :
    -(capWeight s/a)≤finiteSurface a s := by
  have cs := quarter_cos S
  have g : cos s^2≤gapA a s := by
    unfold gapA
    nlinarith only [sin_sq_add_cos_sq s,mul_le_mul_of_nonneg_right
      (pow_le_one₀ A.1.le A.2.le (n:=2)) (sq_nonneg (sin s))]
  have cg : cos s≤sqrt (gapA a s) := by simpa only [sqrt_sq_eq_abs,abs_of_nonneg cs] using sqrt_le_sqrt g
  have b : 1≤sqrt (gapB a s) := by simpa using sqrt_le_sqrt (gapB_one (Ioo_subset_Icc_self A) s)
  have cb : 1+cos s≤sqrt (gapA a s)+sqrt (gapB a s) := by linarith only [cg,b]
  have D : 1+cos s≤sqrt (gapB a s)*(sqrt (gapA a s)+sqrt (gapB a s)) :=
    cb.trans (le_mul_of_one_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) b)
  have p : 0<1+cos s := by linarith only [cs]
  have dd := mul_le_mul_of_nonneg_left D A.1.le
  unfold finiteSurface capWeight
  rw [neg_div,neg_le_neg_iff]
  simpa only [div_div,mul_comm (1+cos s) a,mul_assoc] using
    (one_div_le_one_div_of_le (mul_pos A.1 p) dd)

theorem finite_half_hemisphere_bound {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    -(1/a)≤finiteHalfArea a := by
  have h : (0:ℝ)≤π/2 := by positivity
  have C : ContinuousOn capWeight (uIcc 0 (π/2)) := by
    rw [uIcc_of_le h]; apply continuousOn_const.div (continuousOn_const.add continuous_cos.continuousOn)
    intro s S; change 1+cos s≠0; linarith only [quarter_cos S]
  have K : IntervalIntegrable (fun s=> -(capWeight s/a)) volume 0 (π/2) :=
    (C.div_const a).neg.intervalIntegrable
  have H := intervalIntegral.integral_mono_on (μ:=volume) h K ((finiteSurface_cont A).intervalIntegrable _ _)
    (fun s S=>cap_dominates_density A S)
  simpa only [intervalIntegral.integral_neg,intervalIntegral.integral_div,hemisphere_weight_integral,finiteHalfArea] using H

theorem waist_charge_controls_deficit {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    1/a-1≤waistCharge a/2 := by
  have x : 4*a*(1-a)≤1 := by nlinarith only [sq_nonneg (2*a-1)]
  have y : 4*a^2*(1-a)≤a := by nlinarith only [mul_le_mul_of_nonneg_left x A.1.le]
  have s : (2*a*(1-a))^2≤ang a := by
    unfold ang
    nlinarith only [mul_le_mul_of_nonneg_right y (sub_nonneg.mpr A.2.le),A.2.le]
  have r : 2*a*(1-a)≤sqrt (ang a) :=
    (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) A.1.le) (sub_nonneg.mpr A.2.le)) (sqrt_nonneg _)).mp
      (by rwa [sq_sqrt (ang_pos A).le])
  unfold waistCharge
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (le_div_iff₀ (sq_pos_of_pos A.1)).mpr
  calc _ = 2*a*(1-a) := by field_simp [A.1.ne'] <;> ring
       _ ≤ _ := r

theorem supporting_value_above_caps {a w : ℝ} (A : a∈Ioo (0:ℝ) 1) (W : largeGap≤w) :
    -1<finiteHalfArea a+waistCharge a*(w-halfWidth a) := by
  have p : 0<waistCharge a := div_pos (sqrt_pos.mpr (ang_pos A)) (sq_pos_of_pos A.1)
  have m : halfWidth a<π/4 := (halfWidth_closed_bound A).trans_lt (by nlinarith only [mul_lt_mul_of_pos_left A.2 pi_pos])
  have z : (1/2:ℝ)<w-halfWidth a := by unfold largeGap at W; linarith only [m,W]
  have k := mul_lt_mul_of_pos_left z p
  linarith only [finite_half_hemisphere_bound A,waist_charge_controls_deficit A,k]

#print axioms supporting_value_above_caps
end AdS4CFT3.AnnularRT
