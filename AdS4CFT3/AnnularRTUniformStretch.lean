import AdS4CFT3.AnnularRTReferenceWitness
import AdS4CFT3.AnnularRTModulusStretch
import Mathlib.Analysis.Complex.Norm

/-!
# Uniform cost of matching a finite round regulator

The polar optical density is a Euclidean two-vector norm divided by
t². Its log-radius stretch derivative is uniformly integrable all the
way to the ideal boundary on the catenoid: the scale velocity vanishes
like sin²(s), cancelling the nominal endpoint pole exactly. Consequently
a stretching factor k(δ)→1 contributes o(1), not a change of perimeter.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def trialDensity (a k s : ℝ) := meridianLength (zeta a s) (tVelocity a s) (k*waistSpeed a s)
def trialCutArea (a k l h : ℝ) := ∫s in l..π-h,trialDensity a k s

theorem hypot_perturbation (v x y : ℝ) : |sqrt (v^2+x^2)-sqrt (v^2+y^2)|≤|x-y| := by
  have H := abs_norm_sub_norm_le (⟨v,x⟩:ℂ) (⟨v,y⟩:ℂ)
  simp only [Complex.norm_eq_sqrt_sq_add_sq,Complex.sub_re,Complex.sub_im,sub_self,zero_pow (by decide : 2≠0),
    zero_add,sqrt_sq_eq_abs] at H
  exact H

theorem optical_stretch_error {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (v w k : ℝ) :
    |meridianLength t v (k*w)-meridianLength t v w|≤|k-1| *(sqrt (ang t)*|w|/t^2) := by
  have H := hypot_perturbation v (sqrt (ang t)*(k*w)) (sqrt (ang t)*w)
  simp only [mul_pow,sq_sqrt (ang_pos T).le] at H
  rw [show sqrt (ang t)*(k*w)-sqrt (ang t)*w=(k-1)*sqrt (ang t)*w by ring,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at H
  unfold meridianLength; rw [←sub_div,abs_div,abs_of_nonneg (sq_nonneg t)]
  simp only [mul_pow]
  exact (div_le_div_of_nonneg_right H (sq_nonneg _)).trans_eq (by ring)

theorem bounded_stretch_weight {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) :
    sqrt (ang (zeta a s))*|waistSpeed a s|/(zeta a s)^2≤1/a := by
  have g := (ang_pos A).trans_le (gapA_dominates (Ioo_subset_Icc_self A) s)
  have b : 1≤sqrt (gapB a s) := by simpa only [sqrt_one] using sqrt_le_sqrt (gapB_one (Ioo_subset_Icc_self A) s)
  have x : sqrt (ang a)≤1 := by simpa only [sqrt_one] using sqrt_le_sqrt (show ang a≤1 by unfold ang; linarith only [sq_nonneg a])
  have p := sin_pos_of_pos_of_lt_pi S.1 S.2
  rw [gapA_chart,abs_of_nonneg (waistSpeed_nonneg A.1.le _)]
  calc sqrt (gapA a s)*waistSpeed a s/zeta a s^2=sqrt (ang a)/(a*sqrt (gapB a s)) := by
         unfold waistSpeed zeta
         field_simp [A.1.ne',p.ne',(sqrt_pos.mpr g).ne',(zero_lt_one.trans_le b).ne']
       _ ≤1/a := by
         apply (div_le_div_iff₀ (mul_pos A.1 (zero_lt_one.trans_le b)) A.1).mpr
         linarith only [mul_le_mul_of_nonneg_right (x.trans b) A.1.le,mul_comm (sqrt (gapB a s)) a]

theorem trial_density_error {a s : ℝ} (A : a∈Ioo (0:ℝ) 1) (S : s∈Ioo (0:ℝ) π) (k : ℝ) :
    |trialDensity a k s-trialDensity a 1 s|≤|k-1|/a := by
  unfold trialDensity; rw [one_mul]
  exact (optical_stretch_error (zeta_interior A S) (tVelocity a s) (waistSpeed a s) k).trans
    ((mul_le_mul_of_nonneg_left (bounded_stretch_weight A S) (abs_nonneg (k-1))).trans_eq (by ring))

theorem trial_cut_integrable {a l h : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) (H : h∈Ioc (0:ℝ) (π/2))
    (k : ℝ) : IntervalIntegrable (trialDensity a k) volume l (π-h) := by
  have O : l≤π-h := by linarith only [L.2,H.2]
  let c := (referenceCurve a).stretch k
  have sm : c.smoothOn (Icc l (π-h)) := by
    refine ⟨fun s _=>⟨tVelocity_is_derivative a s,(profile_d A 0 s).const_mul k⟩,?_,?_⟩
    · exact (continuous_const.mul continuous_cos).continuousOn
    · exact (continuous_const.mul (waistSpeed_cont A)).continuousOn
  have C := MeridianCurve.cost_cont sm (fun s S=>(zeta_interior A (by
    exact ⟨L.1.trans_le S.1,by linarith only [S.2,H.1]⟩ : s∈Ioo (0:ℝ) π)).1)
  apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le O]; exact C

theorem trial_cut_error {a l h : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) (H : h∈Ioc (0:ℝ) (π/2)) (k : ℝ) :
    |trialCutArea a k l h-trialCutArea a 1 l h|≤(|k-1|/a)*π := by
  have O : l≤π-h := by linarith only [L.2,H.2]
  have Q := intervalIntegral.norm_integral_le_of_norm_le_const (a:=l) (b:=π-h)
    (f:=fun s=>trialDensity a k s-trialDensity a 1 s) (C:=|k-1|/a) (fun s S=>by
      rw [uIoc_of_le O] at S
      exact trial_density_error A ⟨L.1.trans S.1,by linarith only [S.2,H.1]⟩ k)
  rw [intervalIntegral.integral_sub (trial_cut_integrable A L H k) (trial_cut_integrable A L H 1),Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr O)] at Q
  exact Q.trans (mul_le_mul_of_nonneg_left (by linarith only [L.1,H.1] : π-h-l≤π) (div_nonneg (abs_nonneg _) A.1.le))

theorem reference_trial_halves {a l h : ℝ} (A : a∈Ioo (0:ℝ) 1) (L : l∈Ioc (0:ℝ) (π/2)) (H : h∈Ioc (0:ℝ) (π/2)) :
    trialCutArea a 1 l h=branchIntegral a l+branchIntegral a h := by
  rw [←physical_integral_halves A L H 0]
  apply intervalIntegral.integral_congr; intro s S
  rw [uIcc_of_le (by linarith only [L.2,H.2] : l≤π-h)] at S
  have t : s∈Ioo (0:ℝ) π := ⟨L.1.trans_le S.1,by linarith only [H.1,S.2]⟩
  simpa only [trialDensity,one_mul,MeridianCurve.cost,referenceCurve] using reference_cost A t

#print axioms trial_cut_error
end AdS4CFT3.AnnularRT
