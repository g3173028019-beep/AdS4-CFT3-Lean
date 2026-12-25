import AdS4CFT3.AnnularRTFiniteAction
import AdS4CFT3.AnnularRTDisconnectedCaps
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified dominance windows of the two RT topologies

The regularized connected action is explicitly compared with the two
hemispheres. A whole interval of boundary ratios is certified to have
a connected competitor below the disconnected area, without numerical
root finding. Conversely beyond the maximal rotational modulus no
regular annulus of the explicit Euler family can realize the boundary.
The gap between these sufficient windows is not assigned by guesswork.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

theorem gapA_upper (a s : ℝ) : gapA a s≤1 := by unfold gapA; linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg (sin s))]
theorem gapB_upper {a : ℝ} (A : a∈Icc (0:ℝ) 1) (s : ℝ) : gapB a s≤2 := by
  have q : ang a≤1 := by unfold ang; linarith only [sq_nonneg a]
  have h := mul_le_mul q (sin_sq_le s) (sq_nonneg _) zero_le_one
  unfold gapB; linarith

theorem speed_lower {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    (a*sqrt (ang a)/sqrt 2)*sin s^2≤waistSpeed a s := by
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have l : sqrt (gapA a s)≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt (gapA_upper a s)
  have u := sqrt_le_sqrt (gapB_upper (Ioo_subset_Icc_self A) s)
  have p : sqrt (gapA a s)*sqrt (gapB a s)≤sqrt 2 := by simpa using mul_le_mul l u (sqrt_nonneg _) zero_le_one
  unfold waistSpeed; rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg A.1.le (sqrt_nonneg _)) (sq_nonneg _)) (mul_pos (sqrt_pos.mpr g) (sqrt_pos.mpr b)) p

theorem halfWidth_lower {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    π/4*(a*sqrt (ang a)/sqrt 2)≤halfWidth a := by
  let K := a*sqrt (ang a)/sqrt 2
  have C : Continuous (fun s:ℝ=>K*sin s^2) := continuous_const.mul (continuous_sin.pow 2)
  have h := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤π/2 by positivity)
    (C.intervalIntegrable _ _) ((waistSpeed_cont A).intervalIntegrable _ _) (fun s _=>speed_lower A s)
  rw [intervalIntegral.integral_const_mul,integral_sin_sq] at h
  simp only [sin_zero,zero_mul,sin_pi_div_two,cos_pi_div_two,one_mul,sub_zero,zero_add] at h
  exact (show π/4*(a*sqrt (ang a)/sqrt 2)=K*(π/2/2) by unfold K; ring).trans_le h

theorem halfWidth_one_third : π/18≤halfWidth (1/3) := by
  have H := halfWidth_lower (a:=1/3) (by constructor <;> norm_num)
  have e : sqrt (ang (1/3))=2*sqrt 2/3 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    norm_num [ang,div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [e] at H; field_simp [(sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'] at H ⊢; linarith only [H]

theorem density_uniform_advantage {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (s : ℝ) :
    finiteSurface a s≤ -(1/(a*(2+sqrt 2))) := by
  have G := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have B := zero_lt_one.trans_le (gapB_one (Ioo_subset_Icc_self A) s)
  have ga : sqrt (gapA a s)≤1 := by simpa using sqrt_le_sqrt (gapA_upper a s)
  have gb := sqrt_le_sqrt (gapB_upper (Ioo_subset_Icc_self A) s)
  have den := mul_le_mul gb (add_le_add ga gb) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)
  have two : sqrt 2*(1+sqrt 2)=2+sqrt 2 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [two] at den
  unfold finiteSurface; rw [neg_div]
  apply neg_le_neg
  apply one_div_le_one_div_of_le
  · exact mul_pos (mul_pos A.1 (sqrt_pos.mpr B)) (add_pos (sqrt_pos.mpr G) (sqrt_pos.mpr B))
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left den A.1.le

theorem connected_area_upper {a : ℝ} (A : a∈Ioo (0:ℝ) 1) :
    connectedArea a≤ -π/(a*(2+sqrt 2)) := by
  have H := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤π/2 by positivity) ((finiteSurface_cont A).intervalIntegrable _ _)
    intervalIntegrable_const (fun s _=>density_uniform_advantage A s)
  rw [intervalIntegral.integral_const] at H
  unfold connectedArea finiteHalfArea; simp only [sub_zero,smul_eq_mul] at H
  exact (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

theorem thin_connected_better {a : ℝ} (ap : 0<a) (a3 : a≤1/3) : connectedArea a< -2 := by
  have A : a∈Ioo (0:ℝ) 1 := ⟨ap,by linarith⟩
  have H := connected_area_upper A
  have r : sqrt 2<2 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have d : 0<a*(2+sqrt 2) := by positivity
  apply H.trans_lt ((div_lt_iff₀ d).mpr ?_)
  have h := mul_le_mul_of_nonneg_right a3 (show 0≤2+sqrt 2 by positivity)
  linarith only [h,r,pi_gt_three]

theorem connected_lower_than_two_caps {W : ℝ} (wp : 0<W) (w : W≤π/18) :
    ∃a∈Ioo (0:ℝ) 1,halfWidth a=W ∧ connectedArea a< -2 := by
  have lo : halfWidth 0≤W := halfWidth_endpoints.1.trans_le wp.le
  have hi := w.trans halfWidth_one_third
  obtain ⟨a,A,E⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1/3)
    (halfWidth_cont.mono (Icc_subset_Icc_right (by norm_num : (1/3:ℝ)≤1))) (show W∈Icc (halfWidth 0) (halfWidth (1/3)) from ⟨lo,hi⟩)
  have ap : 0<a := A.1.lt_of_ne (by rintro rfl; exact wp.ne (halfWidth_endpoints.1.symm.trans E))
  exact ⟨a,⟨ap,by linarith only [A.2]⟩,E,thin_connected_better ap A.2⟩

#print axioms connected_lower_than_two_caps
end AdS4CFT3.AnnularRT
