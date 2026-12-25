import AdS4CFT3.DiskQESQuadraticBulkEntropy

/-!
# Quantitative leading feedback expansion of the true nonlinear QES

The fixed point constructed at finite coupling has a uniform O(ε)
height, ε=4G/L². The actual inverse differs from its Jacobi current
by at most 2|v|³ over the uniform subcritical strip. The nonlocal
entropy Hessian therefore induces a controlled O(ε²) correction to
the leading classical inverse shape, not merely a formal series.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

theorem inverse_current_cubic_bound {a v : ℝ} (A : a∈Icc (0:ℝ) 1) (V : |v|≤1/2) :
    |inverseCurrent a v-v|≤2*|v|^3 := by
  let d:=sqrt (1-a*v^2)
  have D : 1/2≤d:=inverse_denominator_lower A V
  have P : 0<d:=by linarith only [D]
  have D0 : 0≤1-a*v^2 := by
    by_contra! N
    have E : d=0:=sqrt_eq_zero_of_nonpos N.le
    linarith only [D,E]
  have E : d^2=1-a*v^2:=sq_sqrt D0
  have U : d≤1 := by nlinarith only [E,P,mul_nonneg A.1 (sq_nonneg v)]
  have B : 1-d≤v^2 := by
    have F : (1-d)*(1+d)=a*v^2:=by nlinarith only [E]
    have K : (1-d)≤(1-d)*(1+d) := by nlinarith only [mul_nonneg (sub_nonneg.mpr U) P.le]
    exact K.trans (F.le.trans (mul_le_of_le_one_left (sq_nonneg v) A.2))
  change |v/d-v|≤_
  rw [show v/d-v=v*(1-d)/d by field_simp [P.ne'],abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr U),abs_of_pos P]
  apply (div_le_iff₀ P).mpr
  have M:=mul_le_mul_of_nonneg_left B (abs_nonneg v)
  rw [←sq_abs v] at M
  have N : |v|^3≤2*|v|^3*d := by
    have K:=mul_nonneg (show 0≤|v|^3 by positivity) (show 0≤2*d-1 by linarith only [D])
    nlinarith only [K]
  nlinarith only [M,N]

theorem exact_gradient_minus_linear {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalGradient S t-eps*slope (sourceOf d (feedbackProfile S)) t|≤2*eps^3*(forceBound d)^3 := by
  unfold physicalGradient; rw [nonlinearSlope_from_inverse]
  apply (inverse_current_cubic_bound (ang_range T) (current_range S (feedbackProfile S) T)).trans
  rw [abs_mul,abs_of_pos S.positive,mul_pow]
  have B:=bounded_slope (force_bound_nonneg d) (fun t T=>source_bound d (feedbackProfile S) T) T
  have C : |slope (sourceOf d (feedbackProfile S)) t|^3≤(forceBound d)^3 :=
    pow_le_pow_left₀ (abs_nonneg _) B _
  calc
    _=2*eps^3*|slope (sourceOf d (feedbackProfile S)) t|^3:=by ring
    _≤_:=mul_le_mul_of_nonneg_left C (by have E:=S.positive; positivity)

theorem fixed_height_bound {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (t : ℝ) :
    |physicalHeight S t|≤2*eps*forceBound d := by
  have H:=(feedbackProfile S).norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  have Z: ‖feedbackProfile S‖≤2*eps*forceBound d := by
    rw [←feedback_fixed S]; exact feedback_step_bound S _
  simpa only [Real.norm_eq_abs,physicalHeight,extension] using H.trans Z

theorem kernel_action_bound (d : FeedbackData) {h : ℝ→ℝ} {M : ℝ} (M0 : 0≤M)
    (H : ∀s∈Icc (0:ℝ) 1,|h s|≤M) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |kernelAct d h t|≤d.kernelBound*M := by
  have E (s : ℝ) (S : s∈uIoc (0:ℝ) 1) : ‖d.kernel (t,s)*h s‖≤d.kernelBound*M := by
    rw [uIoc_of_le zero_le_one] at S
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (d.bounded_kernel t T s (Ioc_subset_Icc_self S)) (H s (Ioc_subset_Icc_self S))
      (abs_nonneg _) d.kernelBound_nonneg
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const E
  simpa [kernelAct,Real.norm_eq_abs] using F

theorem feedback_source_deviation {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |sourceOf d (feedbackProfile S) t-d.base t|≤2*eps*d.kernelBound*forceBound d := by
  rw [physical_source_recovered d _ (physical_height_bound S)]
  have E : physicalSource d (physicalHeight S) t-d.base t=kernelAct d (physicalHeight S) t := by
    unfold physicalSource kernelAct; ring
  change |physicalSource d (physicalHeight S) t-d.base t|≤_
  rw [E]
  have Z : 0≤2*eps*forceBound d := by have F:=force_bound_nonneg d; have E:=S.positive; positivity
  have H:=kernel_action_bound d Z (fun t _=>fixed_height_bound S t) T
  nlinarith only [H]

def leadingError (d : FeedbackData) (eps : ℝ) :=
  2*eps^3*(forceBound d)^3+2*eps^2*d.kernelBound*forceBound d

theorem leading_gradient_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalGradient S t-eps*slope d.base t|≤leadingError d eps := by
  have J:=exact_gradient_minus_linear S T
  have Z : 0≤2*eps*d.kernelBound*forceBound d := by
    have E:=S.positive; have K:=d.kernelBound_nonneg; have C:=force_bound_nonneg d; positivity
  have K:=bounded_slope Z (fun t T=>feedback_source_deviation S T) T
  rw [←slope_sub (source_cont d (feedbackProfile S)) d.base_cont] at K
  have E : |eps*(slope (sourceOf d (feedbackProfile S)) t-slope d.base t)|≤
      2*eps^2*d.kernelBound*forceBound d := by
    rw [abs_mul,abs_of_pos S.positive]
    nlinarith only [mul_le_mul_of_nonneg_left K S.positive.le]
  rw [show physicalGradient S t-eps*slope d.base t=
    (physicalGradient S t-eps*slope (sourceOf d (feedbackProfile S)) t)+
      eps*(slope (sourceOf d (feedbackProfile S)) t-slope d.base t) by ring]
  exact (abs_add_le _ _).trans (add_le_add J E)

theorem leading_shape_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |physicalHeight S t-eps*displacement d.base t|≤leadingError d eps := by
  have J := feedback_subcritical S (feedbackProfile S)
  have IF : IntervalIntegrable (physicalGradient S) volume 0 t :=
    ((inverse_regular (source_cont d (feedbackProfile S)) J).mono (Icc_subset_Icc_right T.2)).intervalIntegrable_of_Icc T.1
  have IG : IntervalIntegrable (fun z=>eps*slope d.base z) volume 0 t :=
    ((slope_regular d.base_cont).const_mul eps).intervalIntegrable _ _
  rw [fixed_physical_shape S T]
  unfold nonlinearShape displacement
  change |(∫z in (0:ℝ)..t,physicalGradient S z)-eps*(∫z in (0:ℝ)..t,slope d.base z)|≤_
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub IF IG]
  have F:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (C:=leadingError d eps) (f:=fun z=>physicalGradient S z-eps*slope d.base z) (fun z Z=>by
      rw [uIoc_of_le T.1] at Z; rw [Real.norm_eq_abs]
      exact leading_gradient_error S ⟨Z.1.le,Z.2.trans T.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at F
  have P : 0≤leadingError d eps := by
    unfold leadingError; have E:=S.positive; have B:=d.kernelBound_nonneg; have C:=force_bound_nonneg d; positivity
  exact F.trans (mul_le_of_le_one_right P T.2)

#print axioms leading_gradient_error
#print axioms leading_shape_error
end AdS4CFT3.DiskQES.Nonlinear
