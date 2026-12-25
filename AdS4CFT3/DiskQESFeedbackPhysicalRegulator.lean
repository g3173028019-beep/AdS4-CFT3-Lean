import AdS4CFT3.DiskQESPhysicalNonlinearCutoff
import AdS4CFT3.DiskQESFeedbackThirdOrderEntropy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Genuine Poincaré cutoff for the self-consistent nonlocal QES

The actual regular feedback solution is O(t³) at the rim:
its slope is O(t²) from the explicit tail current. Consequently
the exponential inverse radius has an O(t²) trace at the exact
physical boundary. The regulator-independent entropy calculated
in the feedback module is now the finite part of the genuine
z-cutoff area, with the fixed circular perimeter subtraction.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT RoughCutoff

theorem slope_quadratic_bound {j : ℝ→ℝ} {M : ℝ} (M0 : 0≤M)
    (H : ∀t∈Icc (0:ℝ) 1,|j t|≤M) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |slope j t|≤M*t^2 := by
  have R : 0≤regularKernel t:=by unfold regularKernel; positivity
  have R1 : regularKernel t≤t^2 := by
    unfold regularKernel; rw [max_eq_right T.1]
    apply (div_le_iff₀ (by linarith only [T.1] : 0<1+t)).mpr
    nlinarith only [mul_nonneg T.1 (sq_nonneg t)]
  have E (s : ℝ) (S : s∈uIoc (0:ℝ) 1) : ‖j (t+(1-t)*s)‖≤M := by
    rw [uIoc_of_le zero_le_one] at S; rw [Real.norm_eq_abs]
    apply H
    exact ⟨by nlinarith only [T.1,mul_nonneg (sub_nonneg.mpr T.2) S.1.le],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2) (sub_nonneg.mpr S.2)]⟩
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const E
  rw [Real.norm_eq_abs] at I
  have B : |tailMean j t|≤M := by simpa [tailMean] using I
  unfold slope; rw [abs_mul,abs_neg,abs_of_nonneg R]
  exact ((mul_le_mul_of_nonneg_left B R).trans (mul_le_mul_of_nonneg_right R1 M0)).trans_eq (mul_comm _ _)

theorem feedback_gradient_rim {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalGradient S t|≤2*eps*forceBound d*t^2 := by
  unfold physicalGradient; rw [nonlinearSlope_from_inverse]
  apply (inverse_current_bound (ang_range T) (current_range S (feedbackProfile S) T)).trans
  rw [abs_mul,abs_of_pos S.positive]
  nlinarith only [mul_le_mul_of_nonneg_left
    (slope_quadratic_bound (force_bound_nonneg d) (fun t T=>source_bound d (feedbackProfile S) T) T)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) S.positive.le)]

theorem feedback_height_rim {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalHeight S t|≤2*eps*forceBound d*t^3 := by
  rw [fixed_physical_shape S T]
  unfold nonlinearShape
  change |∫s in (0:ℝ)..t,physicalGradient S s|≤_
  have Z : 0≤2*eps*forceBound d := by have E:=S.positive; have F:=force_bound_nonneg d; positivity
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (C:=2*eps*forceBound d*t^2) (f:=physicalGradient S) (fun s X=>by
      rw [uIoc_of_le T.1] at X; rw [Real.norm_eq_abs]
      exact (feedback_gradient_rim S ⟨X.1.le,X.2.trans T.2⟩).trans
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ X.1.le T.1).mpr X.2) Z))
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at J
  nlinarith only [J]

theorem exp_flat_trace {x : ℝ} (X : |x|≤1) : |exp (-x)-1|≤exp 1*|x| := by
  have Xn : -x∈Icc (-1:ℝ) 1 := by have B:=abs_le.mp X; exact ⟨by linarith only [B.2],by linarith only [B.1]⟩
  have Z : (0:ℝ)∈Icc (-1:ℝ) 1:=by norm_num
  have E:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=exp)
    (fun t _=>(hasDerivAt_exp t).differentiableAt)
    (fun t T=>by rw [(hasDerivAt_exp t).deriv,Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr T.2)
    (convex_Icc (-1:ℝ) 1) Z Xn
  simpa only [Real.norm_eq_abs,exp_zero,sub_zero,abs_neg] using E

theorem feedback_inverse_radius_trace {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    Trace (inverseRadius (physicalHeight S)) 1 (exp (-1)) (exp 1) (exp 1*(2*eps*forceBound d)) where
  lower_pos:=exp_pos _
  rim:=⟨by rw [exp_le_one_iff]; norm_num,by rw [one_le_exp_iff]; norm_num⟩
  curvature:=by have E:=S.positive; have F:=force_bound_nonneg d; positivity
  val:=by
    intro t T
    have H:=abs_le.mp (physical_height_small S t)
    unfold inverseRadius
    exact ⟨exp_le_exp.mpr (by linarith only [H.2]),exp_le_exp.mpr (by linarith only [H.1])⟩
  error:=by
    intro t T; unfold inverseRadius
    apply (exp_flat_trace (physical_height_small S t)).trans
    have E:=feedback_height_rim S (Ioc_subset_Icc_self T)
    have Z : 0≤2*eps*forceBound d:=by have E:=S.positive; have F:=force_bound_nonneg d; positivity
    calc _≤exp 1*(2*eps*forceBound d*t^3):=mul_le_mul_of_nonneg_left E (exp_pos _).le
         _≤exp 1*(2*eps*forceBound d)*t^2:=by
            nlinarith only [mul_nonneg (mul_nonneg (exp_pos 1).le Z) (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr T.2))]

theorem physical_feedback_area_cutoff {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    Tendsto (fun p=>physicalRayArea p (physicalHeight S) (physicalGradient S) (fun _=>0)-1/p)
      (𝓝[>] (0:ℝ)) (𝓝 (-1+∫t in (0:ℝ)..1,subDensity t (physicalGradient S t) 0)) := by
  have I := (nonlinear_fixed_ray (source_cont d (feedbackProfile S))
      (feedback_subcritical S (feedbackProfile S))).finite
  exact true_spatial_finite_area (extension_cont _) (feedback_inverse_radius_trace S) I

/-- Dimensionless area per angle divided by ε=4G/L². The full
circular perimeter counterterm is 2π/ε times 1/p, p=zcut/R.
The physical entropy finite part includes the vacuum F coefficient
−2π/ε and the actual state-dependent shape response. -/
theorem physical_feedback_entropy_cutoff {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    Tendsto (fun p=>2*π*(physicalRayArea p (physicalHeight S) (physicalGradient S) (fun _=>0)-1/p)/eps+
      2*π*quadraticEntropy d (physicalHeight S))
      (𝓝[>] (0:ℝ)) (𝓝 (-(2*π/eps)+2*π*feedbackEntropy S)) := by
  have H:=(((physical_feedback_area_cutoff S).const_mul (2*π)).div_const eps).add_const (2*π*quadraticEntropy d (physicalHeight S))
  have E : (2*π*(-1+∫t in (0:ℝ)..1,subDensity t (physicalGradient S t) 0))/eps+
      2*π*quadraticEntropy d (physicalHeight S)= -(2*π/eps)+2*π*feedbackEntropy S := by
    unfold feedbackEntropy generalizedQuadratic; ring
  rw [E] at H; exact H

#print axioms feedback_height_rim
#print axioms physical_feedback_entropy_cutoff
end AdS4CFT3.DiskQES.Nonlinear
