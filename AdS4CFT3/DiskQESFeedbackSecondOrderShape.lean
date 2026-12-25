import AdS4CFT3.DiskQESFeedbackLeadingEstimate

/-!
# Actual second-order QES shape produced by the entropy Hessian

The exact nonlinear fixed point has leading Jacobi inverse h₀ and
next coefficient h₁=JacobiInverse(K h₀). There is no geometric
quadratic correction from the even area density: its slope inverse
first departs cubically from the linear current. Explicit uniform
error estimates prove h=εh₀+ε²h₁+O(ε³) for arbitrary continuous
prescribed nonlocal kernel and small positive gravitational coupling.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def leadingShape (d : FeedbackData) := displacement d.base
def firstFeedbackSource (d : FeedbackData) := kernelAct d (leadingShape d)
def firstFeedbackShape (d : FeedbackData) := displacement (firstFeedbackSource d)
def secondError (d : FeedbackData) (eps : ℝ) :=
  2*eps^3*(forceBound d)^3+eps*d.kernelBound*leadingError d eps

theorem leading_shape_cont (d : FeedbackData) : Continuous (leadingShape d) :=
  displacement_regular d.base_cont

theorem first_feedback_cont (d : FeedbackData) : Continuous (firstFeedbackSource d) :=
  kernel_act_cont d (leading_shape_cont d)

theorem kernel_action_sub (d : FeedbackData) {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (t : ℝ) :
    kernelAct d (fun x=>h x-k x) t=kernelAct d h t-kernelAct d k t := by
  have C : Continuous (fun s:ℝ=>d.kernel (t,s)):=d.kernel_cont.comp (continuous_const.prodMk continuous_id)
  unfold kernelAct; simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun s=>d.kernel (t,s)*h s) (g:=fun s=>d.kernel (t,s)*k s)
    ((C.mul H).intervalIntegrable ..) ((C.mul K).intervalIntegrable ..)]

theorem slope_add {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (t : ℝ) :
    slope (fun x=>h x+k x) t=slope h t+slope k t := by
  have A : IntervalIntegrable (fun s=>h (t+(1-t)*s)) volume 0 1 := (H.comp (by fun_prop)).intervalIntegrable _ _
  have B : IntervalIntegrable (fun s=>k (t+(1-t)*s)) volume 0 1 := (K.comp (by fun_prop)).intervalIntegrable _ _
  unfold slope tailMean; rw [intervalIntegral.integral_add A B]; ring

theorem slope_scale (h : ℝ→ℝ) (c t : ℝ) : slope (fun x=>c*h x) t=c*slope h t := by
  unfold slope tailMean; rw [intervalIntegral.integral_const_mul]; ring

theorem source_second_residual {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |sourceOf d (feedbackProfile S) t-(d.base t+eps*firstFeedbackSource d t)|≤
      d.kernelBound*leadingError d eps := by
  have E : sourceOf d (feedbackProfile S)=physicalSource d (physicalHeight S):=
    physical_source_recovered d (feedbackProfile S) (physical_height_bound S)
  rw [E]
  have C : Continuous (physicalHeight S):=extension_cont _
  have C1:=leading_shape_cont d
  have F : physicalSource d (physicalHeight S) t-(d.base t+eps*firstFeedbackSource d t)=
      kernelAct d (fun x=>physicalHeight S x-eps*leadingShape d x) t := by
    unfold physicalSource firstFeedbackSource
    rw [kernel_action_sub d C (C1.const_mul eps),kernel_action_scale]
    change d.base t+kernelAct d (physicalHeight S) t-(d.base t+eps*kernelAct d (leadingShape d) t)=_
    ring
  rw [F]
  have L : 0≤leadingError d eps:=by
    unfold leadingError; have E:=S.positive; have J:=d.kernelBound_nonneg; have K:=force_bound_nonneg d; positivity
  exact kernel_action_bound d L (fun x X=>leading_shape_error S X) T

theorem second_gradient_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalGradient S t-eps*slope d.base t-eps^2*slope (firstFeedbackSource d) t|≤
      secondError d eps := by
  have A:=exact_gradient_minus_linear S T
  have B:=first_feedback_cont d
  have L : 0≤leadingError d eps:=by
    unfold leadingError; have E:=S.positive; have J:=d.kernelBound_nonneg; have K:=force_bound_nonneg d; positivity
  have Q:=bounded_slope (mul_nonneg d.kernelBound_nonneg L) (fun t T=>source_second_residual S T) T
  have C : Continuous (fun t=>d.base t+eps*firstFeedbackSource d t):=d.base_cont.add (B.const_mul eps)
  rw [←slope_sub (source_cont d (feedbackProfile S)) C] at Q
  rw [slope_add d.base_cont (B.const_mul eps),slope_scale] at Q
  have K : |eps*(slope (sourceOf d (feedbackProfile S)) t-(slope d.base t+eps*slope (firstFeedbackSource d) t))|≤
      eps*d.kernelBound*leadingError d eps := by
    rw [abs_mul,abs_of_pos S.positive]
    nlinarith only [mul_le_mul_of_nonneg_left Q S.positive.le]
  rw [show physicalGradient S t-eps*slope d.base t-eps^2*slope (firstFeedbackSource d) t=
      (physicalGradient S t-eps*slope (sourceOf d (feedbackProfile S)) t)+
      eps*(slope (sourceOf d (feedbackProfile S)) t-(slope d.base t+eps*slope (firstFeedbackSource d) t)) by ring]
  exact (abs_add_le _ _).trans (add_le_add A K)

theorem second_shape_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalHeight S t-eps*leadingShape d t-eps^2*firstFeedbackShape d t|≤secondError d eps := by
  have J:=feedback_subcritical S (feedbackProfile S)
  have IF : IntervalIntegrable (physicalGradient S) volume 0 t :=
    ((inverse_regular (source_cont d (feedbackProfile S)) J).mono (Icc_subset_Icc_right T.2)).intervalIntegrable_of_Icc T.1
  have IG : IntervalIntegrable (fun z=>eps*slope d.base z) volume 0 t :=
    ((slope_regular d.base_cont).const_mul eps).intervalIntegrable _ _
  have IH : IntervalIntegrable (fun z=>eps^2*slope (firstFeedbackSource d) z) volume 0 t :=
    ((slope_regular (first_feedback_cont d)).const_mul (eps^2)).intervalIntegrable _ _
  rw [fixed_physical_shape S T]
  unfold nonlinearShape leadingShape firstFeedbackShape displacement
  change |(∫z in (0:ℝ)..t,physicalGradient S z)-eps*(∫z in (0:ℝ)..t,slope d.base z)-
    eps^2*(∫z in (0:ℝ)..t,slope (firstFeedbackSource d) z)|≤_
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub IF IG,←intervalIntegral.integral_sub (IF.sub IG) IH]
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (C:=secondError d eps) (f:=fun z=>physicalGradient S z-eps*slope d.base z-eps^2*slope (firstFeedbackSource d) z) (fun z Z=>by
      rw [uIoc_of_le T.1] at Z; rw [Real.norm_eq_abs]
      exact second_gradient_error S ⟨Z.1.le,Z.2.trans T.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at F
  have P : 0≤secondError d eps := by
    unfold secondError leadingError; have E:=S.positive; have B:=d.kernelBound_nonneg; have C:=force_bound_nonneg d; positivity
  exact F.trans (mul_le_of_le_one_right P T.2)

theorem uniform_second_order_coefficient (d : FeedbackData) :
    ∃δ>0,∀eps∈Ioo (0:ℝ) δ,∀t∈Icc (0:ℝ) 1,
      ∃S : SmallCoupling d eps,
        |(physicalHeight S t-eps*leadingShape d t)/eps^2-firstFeedbackShape d t|≤
          2*eps*(forceBound d)^3+2*eps^2*d.kernelBound*(forceBound d)^3+
            2*eps*d.kernelBound^2*forceBound d := by
  obtain ⟨δ,D,H⟩:=small_coupling_exists d
  refine ⟨δ,D,?_⟩
  intro eps E t T
  let S:=H eps E
  refine ⟨S,?_⟩
  have J:=second_shape_error S T
  rw [show (physicalHeight S t-eps*leadingShape d t)/eps^2-firstFeedbackShape d t=
    (physicalHeight S t-eps*leadingShape d t-eps^2*firstFeedbackShape d t)/eps^2 by field_simp [E.1.ne'] ]
  rw [abs_div,abs_of_nonneg (sq_nonneg eps)]
  apply (div_le_iff₀ (sq_pos_of_pos E.1)).mpr
  unfold secondError leadingError at J
  nlinarith only [J]

#print axioms second_shape_error
#print axioms uniform_second_order_coefficient
end AdS4CFT3.DiskQES.Nonlinear
