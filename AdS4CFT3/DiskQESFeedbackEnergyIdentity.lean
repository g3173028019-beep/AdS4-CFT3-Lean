import AdS4CFT3.DiskQESFeedbackSecondOrderShape
import AdS4CFT3.DiskQESQuadraticEntropyMinimum
import AdS4CFT3.DiskQESNonlinearOptimizedExpansion

/-!
# Exact on-shell quadratic entropy feedback identity

The nonlocal entropy source depends on the actual fixed-point height.
Its exact generalized entropy equals the affine-source Legendre
minimum at that self-consistent force, minus half the quadratic
kernel energy (avoiding double-counting). A true Jacobi integration
by parts then separates the unperturbed O(ε), leading entropy
Hessian O(ε²), geometric cubic term and controlled residual energies.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Nonlinear

def integratedJacobi (j : ℝ→ℝ) := ∫t in (0:ℝ)..1,regularEnergy j t
def crossWork (j k : ℝ→ℝ) := ∫t in (0:ℝ)..1,j t*displacement k t
def feedbackEntropy {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :=
  generalizedQuadratic eps d (physicalHeight S) (physicalGradient S) (fun _=>0)

theorem continuous_tail {j : ℝ→ℝ} (J : Continuous j) : Continuous (tailSource j) :=
  continuous_iff_continuousAt.mpr fun t=>(tail_d J t).continuousAt

theorem tail_add {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) (t : ℝ) :
    tailSource (fun x=>j x+k x) t=tailSource j t+tailSource k t := by
  unfold tailSource; rw [intervalIntegral.integral_add (J.intervalIntegrable ..) (K.intervalIntegrable ..)]

theorem cross_work_current {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) :
    crossWork j k=∫t in (0:ℝ)..1,tailSource j t*slope k t :=
  linear_work J (minimizing_ray K)

theorem cross_work_symm {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) :
    crossWork j k=crossWork k j := by
  rw [cross_work_current J K,cross_work_current K J]
  apply intervalIntegral.integral_congr_uIoo
  intro t T; rw [uIoo_of_le zero_le_one] at T
  change tailSource j t*slope k t=tailSource k t*slope j t
  have A:=radial_current T.1 j
  have B:=radial_current T.1 k
  linear_combination slope k t*A-slope j t*B

theorem jacobi_add {j k : ℝ→ℝ} (J : Continuous j) (K : Continuous k) :
    integratedJacobi (fun x=>j x+k x)=integratedJacobi j+integratedJacobi k-2*crossWork k j := by
  have Cj:=regular_energy_cont J; have Ck:=regular_energy_cont K
  have Cjk : Continuous (fun t=>tailSource j t*slope k t):=(continuous_tail J).mul (slope_regular K)
  have Ckj : Continuous (fun t=>tailSource k t*slope j t):=(continuous_tail K).mul (slope_regular J)
  have E : (fun t=>regularEnergy (fun x=>j x+k x) t)=
    (fun t=>regularEnergy j t+regularEnergy k t-tailSource j t*slope k t-tailSource k t*slope j t) := by
    funext t; unfold regularEnergy; rw [tail_add J K,slope_add J K]; ring
  unfold integratedJacobi
  rw [E,intervalIntegral.integral_sub (f:=fun t=>regularEnergy j t+regularEnergy k t-tailSource j t*slope k t)
    (g:=fun t=>tailSource k t*slope j t) (((Cj.add Ck).sub Cjk).intervalIntegrable ..) (Ckj.intervalIntegrable ..)]
  rw [intervalIntegral.integral_sub (f:=fun t=>regularEnergy j t+regularEnergy k t)
    (g:=fun t=>tailSource j t*slope k t) ((Cj.add Ck).intervalIntegrable ..) (Cjk.intervalIntegrable ..)]
  rw [intervalIntegral.integral_add (Cj.intervalIntegrable ..) (Ck.intervalIntegrable ..),
    ←cross_work_current J K,←cross_work_current K J,cross_work_symm J K]; ring

theorem feedback_cross_pair (d : FeedbackData) (h : ℝ→ℝ) :
    crossWork (kernelAct d h) d.base=kernelPair d (leadingShape d) h := by
  unfold crossWork kernelPair leadingShape
  apply intervalIntegral.integral_congr; intro t _; ring

theorem pair_square_completion (d : FeedbackData) (Sym : SymmetricKernel d)
    {h k : ℝ→ℝ} (H : Continuous h) (K : Continuous k) (eps : ℝ) :
    eps*kernelPair d h k-kernelPair d k k/2 =
      eps^2*kernelPair d h h/2-kernelPair d (fun t=>k t-eps*h t) (fun t=>k t-eps*h t)/2 := by
  have E : (fun t=>k t-eps*h t)=(fun t=>k t+(-eps)*h t) := by funext t; ring
  rw [E,pair_add_left d (h:=k) (k:=fun t=>(-eps)*h t) (v:=fun t=>k t+(-eps)*h t)
    K (H.const_mul _) (K.add (H.const_mul _))]
  rw [pair_add_right d (h:=k) (k:=k) (v:=fun t=>(-eps)*h t) K K (H.const_mul _),
    pair_add_right d (h:=fun t=>(-eps)*h t) (k:=k) (v:=fun t=>(-eps)*h t) (H.const_mul _) K (H.const_mul _),
    pair_scale_right,pair_scale_left,pair_scale_left,pair_scale_right,kernel_pair_symm d K H Sym]
  ring

theorem feedback_entropy_avoids_double_count {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    feedbackEntropy S=exactMinimum eps (sourceOf d (feedbackProfile S))-
      kernelPair d (physicalHeight S) (physicalHeight S)/2 := by
  rw [←physical_exact_minimum S]
  unfold feedbackEntropy generalizedQuadratic exactRayScore quadraticEntropy
  have H : Continuous (physicalHeight S):=extension_cont _
  rw [source_work_split d H H]; ring

theorem feedback_exact_energy_identity {d : FeedbackData} (Sym : SymmetricKernel d)
    {eps : ℝ} (S : SmallCoupling d eps) :
    feedbackEntropy S=
      -(eps/2)*integratedJacobi d.base+
      eps^2*kernelPair d (leadingShape d) (leadingShape d)/2-
      kernelPair d (fun t=>physicalHeight S t-eps*leadingShape d t)
        (fun t=>physicalHeight S t-eps*leadingShape d t)/2-
      (eps/2)*integratedJacobi (kernelAct d (physicalHeight S))+
      eps^3*(∫t in (0:ℝ)..1,cubicDensity eps (sourceOf d (feedbackProfile S)) t) := by
  have H : Continuous (physicalHeight S):=extension_cont _
  have J:=source_cont d (feedbackProfile S)
  have E : sourceOf d (feedbackProfile S)=(fun t=>d.base t+kernelAct d (physicalHeight S) t) :=
    physical_source_recovered d (feedbackProfile S) (physical_height_bound S)
  rw [feedback_entropy_avoids_double_count S,exact_entropy_three_orders J S.positive (feedback_subcritical S _)]
  have A : (∫t in (0:ℝ)..1,regularEnergy (sourceOf d (feedbackProfile S)) t)=
      integratedJacobi d.base+integratedJacobi (kernelAct d (physicalHeight S))-
      2*kernelPair d (leadingShape d) (physicalHeight S) := by
    change integratedJacobi (sourceOf d (feedbackProfile S))=_
    rw [E,jacobi_add d.base_cont (kernel_act_cont d H),feedback_cross_pair]
  rw [A]
  have F:=pair_square_completion d Sym (leading_shape_cont d) H eps
  linear_combination F

#print axioms feedback_entropy_avoids_double_count
#print axioms feedback_exact_energy_identity
end AdS4CFT3.DiskQES.Nonlinear
