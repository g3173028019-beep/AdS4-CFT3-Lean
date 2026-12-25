import AdS4CFT3.DiskQESQuadraticBulkEntropy
import AdS4CFT3.DiskQESNonlinearExactMinimum

/-!
# Exact generalized entropy comparison with nonlocal bulk Hessian

The actual fixed point has its entropy gradient consistent with its
own shape. Relative to this solution, the true generalized entropy
difference is a sum of the exact nonlinear area support gap and the
quadratic kernel applied to the displacement difference. Thus a
positive-semidefinite prescribed entropy Hessian gives a global
minimum among admissible anchored graph rays (including arbitrary
angular gradient in the area). Symmetry alone ensures the fixed point
is the correct stationary sourced radial solution, not global
minimality for every possible quantum state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def generalizedQuadratic (eps : ℝ) (d : FeedbackData) (h g q : ℝ→ℝ) :=
  (∫t in (0:ℝ)..1,subDensity t (g t) (q t))/eps+quadraticEntropy d h

def PositiveKernel (d : FeedbackData) : Prop :=
  ∀h : ℝ→ℝ, Continuous h → 0≤kernelPair d h h

theorem physical_source_cont (d : FeedbackData) {h : ℝ→ℝ} (H : Continuous h) :
    Continuous (physicalSource d h) :=
  d.base_cont.add (kernel_act_cont d H)

theorem entropy_difference (d : FeedbackData) (S : SymmetricKernel d)
    {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) :
    quadraticEntropy d k-quadraticEntropy d h=
      (∫t in (0:ℝ)..1,physicalSource d h t*(k t-h t))+kernelPair d (fun t=>k t-h t) (fun t=>k t-h t)/2 := by
  let w:=fun t=>k t-h t
  have CW : Continuous w:=K.sub H
  have E:=exact_entropy_path d S H CW 1
  have F : affinePath h w 1=k := by funext t; unfold affinePath w; ring
  rw [F] at E
  change quadraticEntropy d k-quadraticEntropy d h=
    (∫t in (0:ℝ)..1,physicalSource d h t*w t)+kernelPair d w w/2
  linarith only [E]


theorem physical_exact_minimum {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    exactRayScore eps (physicalSource d (physicalHeight S)) (physicalHeight S) (physicalGradient S) (fun _=>0)=
      exactMinimum eps (sourceOf d (feedbackProfile S)) := by
  have E : sourceOf d (feedbackProfile S)=physicalSource d (physicalHeight S) :=
    physical_source_recovered d (feedbackProfile S) (physical_height_bound S)
  rw [←E]
  unfold exactRayScore exactMinimum physicalGradient
  congr 1
  apply intervalIntegral.integral_congr
  intro t T; rw [uIcc_of_le zero_le_one] at T
  change sourceOf d (feedbackProfile S) t*physicalHeight S t=
    sourceOf d (feedbackProfile S) t*nonlinearShape eps (sourceOf d (feedbackProfile S)) t
  rw [fixed_physical_shape S T]

theorem quadratic_generalized_gap {d : FeedbackData} (Sym : SymmetricKernel d)
    {eps : ℝ} (S : SmallCoupling d eps) {h g q : ℝ→ℝ} (C : Continuous h) :
    generalizedQuadratic eps d h g q-
      generalizedQuadratic eps d (physicalHeight S) (physicalGradient S) (fun _=>0)=
      exactRayScore eps (sourceOf d (feedbackProfile S)) h g q-
        exactMinimum eps (sourceOf d (feedbackProfile S))+
        kernelPair d (fun t=>h t-physicalHeight S t) (fun t=>h t-physicalHeight S t)/2 := by
  have B : Continuous (physicalHeight S):=extension_cont (feedbackProfile S)
  have J:=physical_source_cont d B
  have E : sourceOf d (feedbackProfile S)=physicalSource d (physicalHeight S) :=
    physical_source_recovered d (feedbackProfile S) (physical_height_bound S)
  rw [←physical_exact_minimum S,E]
  have I : IntervalIntegrable (fun t=>physicalSource d (physicalHeight S) t*h t) volume 0 1 :=
    (J.mul C).intervalIntegrable _ _
  have I0 : IntervalIntegrable (fun t=>physicalSource d (physicalHeight S) t*physicalHeight S t) volume 0 1 :=
    (J.mul B).intervalIntegrable _ _
  have A:=entropy_difference d Sym (h:=physicalHeight S) (k:=h) B C
  simp_rw [mul_sub] at A
  rw [intervalIntegral.integral_sub (f:=fun t=>physicalSource d (physicalHeight S) t*h t) (g:=fun t=>physicalSource d (physicalHeight S) t*physicalHeight S t) I I0] at A
  unfold generalizedQuadratic exactRayScore
  linear_combination A

theorem nonlinear_quadratic_entropy_minimum {d : FeedbackData} (Sym : SymmetricKernel d) (PSD : PositiveKernel d)
    {eps : ℝ} (S : SmallCoupling d eps) {h g q : ℝ→ℝ} (C : Continuous h) (W : FixedRay h g q) :
    generalizedQuadratic eps d (physicalHeight S) (physicalGradient S) (fun _=>0)≤
      generalizedQuadratic eps d h g q := by
  apply sub_nonneg.mp; rw [quadratic_generalized_gap Sym S C]
  have J := source_cont d (feedbackProfile S)
  have A:=exact_minimizes J W S.positive (feedback_subcritical S (feedbackProfile S))
  have B:=PSD (fun t=>h t-physicalHeight S t) (C.sub (extension_cont _))
  linarith only [A,B]

#print axioms quadratic_generalized_gap
#print axioms nonlinear_quadratic_entropy_minimum
end AdS4CFT3.DiskQES.Nonlinear
