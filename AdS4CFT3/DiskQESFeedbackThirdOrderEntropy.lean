import AdS4CFT3.DiskQESFeedbackEnergyContinuity

/-!
# The actual cubic on-shell QES coefficient with a nonlocal entropy Hessian

For a symmetric quadratic bulk entropy model, let h₀ be the leading
Jacobi inverse, j₁=K h₀ the next entropy force. The self-consistent
exact small-coupling solution has
S_gen,min = −ε E(j₀)/2 + ε² <h₀,K h₀>/2
            −ε³ [E(j₁)/2 + ∫t² E₀(t)²/8] + o(ε³).
The geometric term and the nonlocal entropy feedback term are
independently derived, with quantitative error bounds uniform over
the closed hemisphere. No cubic bulk entropy kernel or independent
metric correction is included in this specified model.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def firstErrorScaled (d : FeedbackData) (eps : ℝ) :=
  2*eps*(forceBound d)^3+2*d.kernelBound*forceBound d
def scaledFeedbackSource {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (t : ℝ) :=
  kernelAct d (physicalHeight S) t/eps

theorem leading_error_factor (d : FeedbackData) (eps : ℝ) :
    leadingError d eps=eps^2*firstErrorScaled d eps := by unfold leadingError firstErrorScaled; ring

theorem first_error_scaled_nonneg {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    0≤firstErrorScaled d eps := by
  unfold firstErrorScaled; have E:=S.positive; have F:=force_bound_nonneg d; have K:=d.kernelBound_nonneg; positivity

theorem leading_shape_uniform (d : FeedbackData) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |leadingShape d t|≤forceBound d := by
  unfold leadingShape displacement
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t) (C:=d.baseBound) (f:=slope d.base)
    (fun s S=>by rw [uIoc_of_le T.1] at S; rw [Real.norm_eq_abs];
                 exact bounded_slope d.baseBound_nonneg d.bounded_base ⟨S.1.le,S.2.trans T.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg T.1] at I
  exact (I.trans (mul_le_of_le_one_right d.baseBound_nonneg T.2)).trans (le_add_of_nonneg_right d.kernelBound_nonneg)

theorem scaled_feedback_cont {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    Continuous (scaledFeedbackSource S) :=
  (kernel_act_cont d (extension_cont _)).div_const _

theorem scaled_feedback_bound {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |scaledFeedbackSource S t|≤2*d.kernelBound*forceBound d := by
  have Z : 0≤2*eps*forceBound d:=by have E:=S.positive; have F:=force_bound_nonneg d; positivity
  have H:=kernel_action_bound d Z (fun t _=>fixed_height_bound S t) T
  unfold scaledFeedbackSource; rw [abs_div,abs_of_pos S.positive]
  apply (div_le_iff₀ S.positive).mpr; nlinarith only [H]

theorem first_feedback_bound (d : FeedbackData) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |firstFeedbackSource d t|≤2*d.kernelBound*forceBound d := by
  unfold firstFeedbackSource
  have H:=kernel_action_bound d (force_bound_nonneg d) (fun t T=>leading_shape_uniform d T) T
  nlinarith only [H,mul_nonneg d.kernelBound_nonneg (force_bound_nonneg d)]

theorem scaled_feedback_difference {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |scaledFeedbackSource S t-firstFeedbackSource d t|≤d.kernelBound*eps*firstErrorScaled d eps := by
  have L : 0≤leadingError d eps := by rw [leading_error_factor]; exact mul_nonneg (sq_nonneg _) (first_error_scaled_nonneg S)
  have A : |kernelAct d (fun t=>physicalHeight S t-eps*leadingShape d t) t|≤d.kernelBound*leadingError d eps :=
    kernel_action_bound d L (fun t T=>leading_shape_error S T) T
  rw [kernel_action_sub d (h:=physicalHeight S) (k:=fun t=>eps*leadingShape d t) (extension_cont (feedbackProfile S)) ((leading_shape_cont d).const_mul eps),kernel_action_scale] at A
  change |kernelAct d (physicalHeight S) t-eps*firstFeedbackSource d t|≤_ at A
  unfold scaledFeedbackSource
  rw [show kernelAct d (physicalHeight S) t/eps-firstFeedbackSource d t=
    (kernelAct d (physicalHeight S) t-eps*firstFeedbackSource d t)/eps by field_simp [S.positive.ne'] ]
  rw [abs_div,abs_of_pos S.positive]
  apply (div_le_iff₀ S.positive).mpr
  rw [leading_error_factor] at A; nlinarith only [A]

theorem jacobi_feedback_ratio {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    integratedJacobi (kernelAct d (physicalHeight S)) / eps^2=integratedJacobi (scaledFeedbackSource S) := by
  have E : kernelAct d (physicalHeight S)=(fun t=>eps*scaledFeedbackSource S t) := by
    funext t; unfold scaledFeedbackSource; field_simp [S.positive.ne']
  rw [E,jacobi_scale,mul_div_cancel_left₀ _ (pow_ne_zero 2 S.positive.ne')]

theorem jacobi_feedback_limit_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    |integratedJacobi (kernelAct d (physicalHeight S))/eps^2-integratedJacobi (firstFeedbackSource d)|≤
      4*d.kernelBound^2*forceBound d*eps*firstErrorScaled d eps := by
  rw [jacobi_feedback_ratio S]
  have M : 0≤2*d.kernelBound*forceBound d:=by have F:=force_bound_nonneg d; have K:=d.kernelBound_nonneg; positivity
  have D : 0≤d.kernelBound*eps*firstErrorScaled d eps := by
    have E:=S.positive; have F:=first_error_scaled_nonneg S; have K:=d.kernelBound_nonneg; positivity
  have A:=integrated_source_difference (scaled_feedback_cont S) (first_feedback_cont d) M D
    (fun t T=>scaled_feedback_bound S T) (fun t T=>first_feedback_bound d T)
    (fun t T=>scaled_feedback_difference S T)
  nlinarith only [A]

theorem geometric_feedback_limit_error {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    |(∫t in (0:ℝ)..1,cubicDensity eps (sourceOf d (feedbackProfile S)) t)-
      (∫t in (0:ℝ)..1,cubicDensity 0 d.base t)|≤
      4*eps*d.kernelBound*(forceBound d)^4+eps^2*(forceBound d)^6/2 := by
  have M:=force_bound_nonneg d
  have D : 0≤2*eps*d.kernelBound*forceBound d:=by have E:=S.positive; have K:=d.kernelBound_nonneg; positivity
  have A:=integrated_cubic_deviation (source_cont d (feedbackProfile S)) d.base_cont M D
    (fun t T=>source_bound d (feedbackProfile S) T)
    (fun t T=>(d.bounded_base t T).trans (le_add_of_nonneg_right d.kernelBound_nonneg))
    (fun t T=>feedback_source_deviation S T) (feedback_subcritical S (feedbackProfile S))
  nlinarith only [A]

def feedbackCubicCoefficient (d : FeedbackData) :=
  -integratedJacobi (firstFeedbackSource d)/2+∫t in (0:ℝ)..1,cubicDensity 0 d.base t
def thirdCoefficientError (d : FeedbackData) (eps : ℝ) :=
  eps*d.kernelBound*(firstErrorScaled d eps)^2/2+
    2*d.kernelBound^2*forceBound d*eps*firstErrorScaled d eps+
    4*eps*d.kernelBound*(forceBound d)^4+eps^2*(forceBound d)^6/2

theorem physical_third_coefficient_error {d : FeedbackData} (Sym : SymmetricKernel d)
    {eps : ℝ} (S : SmallCoupling d eps) :
    |(feedbackEntropy S+(eps/2)*integratedJacobi d.base-
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2)/eps^3-feedbackCubicCoefficient d|≤
      thirdCoefficientError d eps := by
  have eps0:=S.positive
  have L : 0≤leadingError d eps:=by rw [leading_error_factor]; exact mul_nonneg (sq_nonneg _) (first_error_scaled_nonneg S)
  have P : |kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t) (fun t=>physicalHeight S t-eps*leadingShape d t)|≤
      leadingError d eps*d.kernelBound*leadingError d eps :=
    pair_sup_bound d L L (fun t T=>leading_shape_error S T) (fun t T=>leading_shape_error S T)
  have J:=jacobi_feedback_limit_error S
  have G:=geometric_feedback_limit_error S
  let r:=kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t) (fun t=>physicalHeight S t-eps*leadingShape d t)
  let e:=integratedJacobi (kernelAct d (physicalHeight S))
  let e1:=integratedJacobi (firstFeedbackSource d)
  let c:=∫t in (0:ℝ)..1,cubicDensity eps (sourceOf d (feedbackProfile S)) t
  let c0:=∫t in (0:ℝ)..1,cubicDensity 0 d.base t
  rw [feedback_exact_energy_identity Sym S]
  change |(-(eps/2)*integratedJacobi d.base+
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2-r/2-(eps/2)*e+eps^3*c+
      (eps/2)*integratedJacobi d.base-eps^2*kernelPair d (leadingShape d) (leadingShape d)/2)/eps^3-
      (-e1/2+c0)|≤_
  rw [show (-(eps/2)*integratedJacobi d.base+
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2-r/2-(eps/2)*e+eps^3*c+
      (eps/2)*integratedJacobi d.base-eps^2*kernelPair d (leadingShape d) (leadingShape d)/2)/eps^3-
      (-e1/2+c0)=(-r/(2*eps^3)-(e/eps^2-e1)/2)+(c-c0) by field_simp [S.positive.ne']; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_div,abs_neg,abs_of_pos (by positivity : 0<2*eps^3),abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have P1 : |r|/(2*eps^3)≤eps*d.kernelBound*(firstErrorScaled d eps)^2/2 := by
    apply (div_le_iff₀ (by have E:=S.positive; positivity)).mpr
    rw [leading_error_factor] at P
    change |r|≤_ at P
    nlinarith only [P]
  have J1 : |e/eps^2-e1|/2≤2*d.kernelBound^2*forceBound d*eps*firstErrorScaled d eps := by
    change |e/eps^2-e1|≤_ at J
    linarith only [J]
  change |c-c0|≤_ at G
  unfold thirdCoefficientError; linarith only [P1,J1,G]

def renormalizedFeedbackEntropy (d : FeedbackData) (eps : ℝ) : ℝ := by
  classical
  exact if S : SmallCoupling d eps then feedbackEntropy S else 0

theorem actual_third_entropy_limit (d : FeedbackData) (Sym : SymmetricKernel d) :
    Tendsto (fun eps:ℝ=>(renormalizedFeedbackEntropy d eps+(eps/2)*integratedJacobi d.base-
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2)/eps^3)
      (𝓝[>] (0:ℝ)) (𝓝 (feedbackCubicCoefficient d)) := by
  obtain ⟨δ,D,H⟩:=small_coupling_exists d
  have C : Continuous (thirdCoefficientError d) := by unfold thirdCoefficientError firstErrorScaled; fun_prop
  have Z : thirdCoefficientError d 0=0 := by simp [thirdCoefficientError]
  have Lim:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rw [Z] at Lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero_norm' _ Lim
  filter_upwards [Ioo_mem_nhdsGT D] with eps E
  have S:=H eps E
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,renormalizedFeedbackEntropy,dif_pos S]
  exact physical_third_coefficient_error Sym S

#print axioms physical_third_coefficient_error
#print axioms actual_third_entropy_limit
end AdS4CFT3.DiskQES.Nonlinear
