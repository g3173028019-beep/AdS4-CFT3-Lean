import AdS4CFT3.DiskQESNonlinearFeedbackSpace

/-!
# Exact small-coupling QES with a nonlocal entropy Hessian

A continuous (not necessarily sign-definite) two-depth kernel supplies
the state-dependent entropy force. The exact geometric inverse is
Lipschitz on the physical subcritical range, the depth primitive has
norm at most one, and the clipped shape force is globally Lipschitz
on the complete compact-profile space. This proves a genuine regular
nonlinear fixed point once 4G/L² is sufficiently small.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskQES.Nonlinear
open AnnularRT

def forceBound (d : FeedbackData) := d.baseBound+d.kernelBound

theorem force_bound_nonneg (d : FeedbackData) : 0≤forceBound d :=
  add_nonneg d.baseBound_nonneg d.kernelBound_nonneg

structure SmallCoupling (d : FeedbackData) (eps : ℝ) : Prop where
  positive : 0<eps
  currentBound : eps*forceBound d≤1/2
  contractionBound : 4*eps*d.kernelBound≤1/2

theorem small_coupling_exists (d : FeedbackData) :
    ∃δ>0,∀eps∈Ioo (0:ℝ) δ,SmallCoupling d eps := by
  let δ:=1/(8*(1+forceBound d))
  have F:=force_bound_nonneg d
  have D : 0<δ:=by unfold δ; positivity
  refine ⟨δ,D,?_⟩
  intro eps E
  have H : δ*(8*(1+forceBound d))=1 := by unfold δ; field_simp [show 8*(1+forceBound d)≠0 by positivity]
  have Q : eps*forceBound d≤δ*forceBound d:=mul_le_mul_of_nonneg_right E.2.le F
  refine ⟨E.1,?_,?_⟩
  · nlinarith only [Q,H,D]
  · have K : d.kernelBound≤forceBound d := le_add_of_nonneg_left d.baseBound_nonneg
    have Q1 : eps*d.kernelBound≤eps*forceBound d:=mul_le_mul_of_nonneg_left K E.1.le
    nlinarith only [Q,Q1,H,D]

theorem current_range {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    (h : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |eps*slope (sourceOf d h) t|≤1/2 := by
  rw [abs_mul,abs_of_pos S.positive]
  exact (mul_le_mul_of_nonneg_left (bounded_slope (force_bound_nonneg d) (fun t T=>source_bound d h T) T) S.positive.le).trans S.currentBound

theorem ang_range {t : ℝ} (T : t∈Icc (0:ℝ) 1) : ang t∈Icc (0:ℝ) 1 :=
  ⟨ang_nonneg_closed T,by unfold ang; linarith only [sq_nonneg t]⟩

theorem feedback_subcritical {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    (h : Profile) : Subcritical eps (sourceOf d h) := by
  intro t T
  have E:=inverse_denominator_lower (ang_range T) (current_range S h T)
  have H : 0<sqrt (1-ang t*(eps*slope (sourceOf d h) t)^2):=by linarith only [E]
  apply sqrt_pos.mp
  have R : discriminant eps (sourceOf d h) t=1-ang t*(eps*slope (sourceOf d h) t)^2 := by
    unfold discriminant sourceSquare; ring
  rwa [R]

def feedbackStep {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (h : Profile) : Profile :=
  ⟨fun t=>nonlinearShape eps (sourceOf d h) t,
    (nonlinear_shape_cont (source_cont d h) (feedback_subcritical S h)).restrict⟩

theorem slope_feedback_difference {d : FeedbackData} (f g : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |slope (sourceOf d f) t-slope (sourceOf d g) t|≤d.kernelBound*dist f g := by
  rw [slope_sub (source_cont d f) (source_cont d g)]
  exact bounded_slope (mul_nonneg d.kernelBound_nonneg dist_nonneg)
    (fun t T=>source_difference d f g T) T

theorem feedback_slope_lip {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    (f g : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |nonlinearSlope eps (sourceOf d f) t-nonlinearSlope eps (sourceOf d g) t|≤
      4*eps*d.kernelBound*dist f g := by
  rw [nonlinearSlope_from_inverse,nonlinearSlope_from_inverse]
  apply (inverse_current_lipschitz (ang_range T) (current_range S f T) (current_range S g T)).trans
  rw [←mul_sub,abs_mul,abs_of_pos S.positive]
  nlinarith only [mul_le_mul_of_nonneg_left (slope_feedback_difference (d:=d) f g T) (mul_nonneg (by norm_num : (0:ℝ)≤4) S.positive.le)]

theorem feedback_slope_bound {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    (h : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |nonlinearSlope eps (sourceOf d h) t|≤2*eps*forceBound d := by
  rw [nonlinearSlope_from_inverse]
  apply (inverse_current_bound (ang_range T) (current_range S h T)).trans
  rw [abs_mul,abs_of_pos S.positive]
  nlinarith only [mul_le_mul_of_nonneg_left
    (bounded_slope (force_bound_nonneg d) (fun t T=>source_bound d h T) T) (mul_nonneg (by norm_num : (0:ℝ)≤2) S.positive.le)]

theorem feedback_step_bound {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (h : Profile) :
    ‖feedbackStep S h‖≤2*eps*forceBound d := by
  have Z : 0≤2*eps*forceBound d := by have F:=force_bound_nonneg d; have E:=S.positive; positivity
  apply (ContinuousMap.norm_le _ Z).mpr
  intro t
  change ‖∫z in (0:ℝ)..t.val,nonlinearSlope eps (sourceOf d h) z‖≤_
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t.val)
    (C:=2*eps*forceBound d) (f:=nonlinearSlope eps (sourceOf d h)) (fun z Z=>by
      rw [uIoc_of_le t.2.1] at Z; rw [Real.norm_eq_abs]
      exact feedback_slope_bound S h ⟨Z.1.le,Z.2.trans t.2.2⟩)
  apply J.trans
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right Z t.2.2

theorem feedback_step_dist {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (f g : Profile) :
    dist (feedbackStep S f) (feedbackStep S g)≤4*eps*d.kernelBound*dist f g := by
  have Z : 0≤4*eps*d.kernelBound*dist f g := by
    have K:=d.kernelBound_nonneg; have E:=S.positive; positivity
  apply (ContinuousMap.dist_le Z).mpr
  intro t
  let F:=nonlinearSlope eps (sourceOf d f)
  let G:=nonlinearSlope eps (sourceOf d g)
  have IF : IntervalIntegrable F volume 0 t.val :=
    ((inverse_regular (source_cont d f) (feedback_subcritical S f)).mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
  have IG : IntervalIntegrable G volume 0 t.val :=
    ((inverse_regular (source_cont d g) (feedback_subcritical S g)).mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
  change |(∫z in (0:ℝ)..t.val,F z)-(∫z in (0:ℝ)..t.val,G z)|≤_
  rw [←intervalIntegral.integral_sub IF IG]
  have J:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t.val)
    (C:=4*eps*d.kernelBound*dist f g) (f:=fun z=>F z-G z) (fun z Z=>by
      rw [uIoc_of_le t.2.1] at Z; rw [Real.norm_eq_abs]
      exact feedback_slope_lip S f g ⟨Z.1.le,Z.2.trans t.2.2⟩)
  rw [Real.norm_eq_abs] at J; apply J.trans
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right Z t.2.2

theorem feedback_contracting {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    ContractingWith (1/2:ℝ≥0) (feedbackStep S) := by
  constructor
  · norm_num
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    apply (feedback_step_dist S f g).trans
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact mul_le_mul_of_nonneg_right S.contractionBound dist_nonneg

def feedbackProfile {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) : Profile :=
  (feedback_contracting S).fixedPoint (feedbackStep S)

theorem feedback_fixed {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    feedbackStep S (feedbackProfile S)=feedbackProfile S :=
  (feedback_contracting S).fixedPoint_isFixedPt

theorem physical_height_bound {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    ‖feedbackProfile S‖≤1 := by
  rw [←feedback_fixed S]
  -- Restrict the bound to the fixed point exactly once.
  have H:=feedback_step_bound S (feedbackProfile S)
  linarith only [H,S.currentBound]

#print axioms feedback_contracting
#print axioms feedback_fixed
end AdS4CFT3.DiskQES.Nonlinear
