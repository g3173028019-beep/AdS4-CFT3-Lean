import AdS4CFT3.DiskQESNonlinearFeedbackBounds
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A continuous nonlocal bulk entropy Hessian on the closed hemisphere

A quadratic bulk entropy model has shape force
j₀(t)+∫₀¹K(t,s)h(s)ds with a continuous kernel. This is a prescribed
Hessian of the bulk entropy, not its derivation from arbitrary states.
For the contraction construction only, extend the height by the
closed-depth projection and clip its value to [−1,1]. The clipping
is 1-Lipschitz and disappears for the small physical solution.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskQES.Nonlinear

abbrev Profile := C(Icc (0:ℝ) 1,ℝ)

def extension (h : Profile) (t : ℝ) : ℝ := h (projIcc 0 1 zero_le_one t)
def clipHeight (x : ℝ) := max (-1) (min 1 x)

theorem extension_cont (h : Profile) : Continuous (extension h) :=
  h.continuous.comp continuous_projIcc

theorem extension_at (h : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    extension h t=h ⟨t,T⟩ := by simp [extension,projIcc_of_mem _ T]

theorem clip_lipschitz : LipschitzWith 1 clipHeight :=
  (LipschitzWith.id.const_min 1).const_max (-1)

theorem clip_bound (x : ℝ) : |clipHeight x|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_identity {x : ℝ} (X : |x|≤1) : clipHeight x=x := by
  obtain ⟨A,B⟩:=abs_le.mp X
  unfold clipHeight; rw [min_eq_right B,max_eq_right A]

theorem clip_difference (f g : Profile) (t : ℝ) :
    |clipHeight (extension f t)-clipHeight (extension g t)|≤dist f g := by
  have H:=clip_lipschitz.dist_le_mul (extension f t) (extension g t)
  have E:=ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) (projIcc 0 1 zero_le_one t)
  rw [NNReal.coe_one,one_mul] at H
  simpa only [Real.dist_eq] using H.trans (show dist (extension f t) (extension g t)≤dist f g from E)

structure FeedbackData where
  base : ℝ→ℝ
  kernel : ℝ×ℝ→ℝ
  base_cont : Continuous base
  kernel_cont : Continuous kernel
  baseBound : ℝ
  kernelBound : ℝ
  baseBound_nonneg : 0≤baseBound
  kernelBound_nonneg : 0≤kernelBound
  bounded_base : ∀t∈Icc (0:ℝ) 1, |base t|≤baseBound
  bounded_kernel : ∀t∈Icc (0:ℝ) 1,∀s∈Icc (0:ℝ) 1, |kernel (t,s)|≤kernelBound

theorem feedback_data_exists {j : ℝ→ℝ} {K : ℝ×ℝ→ℝ}
    (J : Continuous j) (C : Continuous K) :
    ∃d : FeedbackData,d.base=j ∧ d.kernel=K := by
  obtain ⟨A,HA⟩:= (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn J.continuousOn
  obtain ⟨B,HB⟩:= ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn C.continuousOn
  refine ⟨⟨j,K,J,C,max 0 A,max 0 B,le_max_left _ _,le_max_left _ _,?_,?_⟩,rfl,rfl⟩
  · intro t T; exact (by simpa only [Real.norm_eq_abs] using HA t T : |j t|≤A).trans (le_max_right _ _)
  · intro t T s S; exact (by simpa only [Real.norm_eq_abs] using HB (t,s) ⟨T,S⟩ : |K (t,s)|≤B).trans (le_max_right _ _)

def sourceOf (d : FeedbackData) (h : Profile) (t : ℝ) :=
  d.base t+∫s in (0:ℝ)..1,d.kernel (t,s)*clipHeight (extension h s)

def physicalSource (d : FeedbackData) (h : ℝ→ℝ) (t : ℝ) :=
  d.base t+∫s in (0:ℝ)..1,d.kernel (t,s)*h s

theorem source_cont (d : FeedbackData) (h : Profile) : Continuous (sourceOf d h) := by
  have C : Continuous (fun q:ℝ×ℝ=>d.kernel q*clipHeight (extension h q.2)) :=
    d.kernel_cont.mul (clip_lipschitz.continuous.comp ((extension_cont h).comp continuous_snd))
  exact d.base_cont.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) C 0 1)

theorem source_bound (d : FeedbackData) (h : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |sourceOf d h t|≤d.baseBound+d.kernelBound := by
  have E (s : ℝ) (S : s∈uIoc (0:ℝ) 1) :
      ‖d.kernel (t,s)*clipHeight (extension h s)‖≤d.kernelBound := by
    rw [uIoc_of_le zero_le_one] at S
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (clip_bound _)).trans
      (d.bounded_kernel t T s (Ioc_subset_Icc_self S))
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const E
  rw [Real.norm_eq_abs] at I
  unfold sourceOf
  exact (abs_add_le _ _).trans
    (add_le_add (d.bounded_base t T) (by simpa using I))

theorem source_difference (d : FeedbackData) (f g : Profile) {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    |sourceOf d f t-sourceOf d g t|≤d.kernelBound*dist f g := by
  have C (h : Profile) : Continuous (fun s=>d.kernel (t,s)*clipHeight (extension h s)) :=
    (d.kernel_cont.comp (continuous_const.prodMk continuous_id)).mul
      (clip_lipschitz.continuous.comp (extension_cont h))
  unfold sourceOf
  rw [add_sub_add_left_eq_sub,←intervalIntegral.integral_sub ((C f).intervalIntegrable ..) ((C g).intervalIntegrable ..)]
  have E (s : ℝ) (S : s∈uIoc (0:ℝ) 1) :
      ‖d.kernel (t,s)*clipHeight (extension f s)-d.kernel (t,s)*clipHeight (extension g s)‖≤d.kernelBound*dist f g := by
    rw [uIoc_of_le zero_le_one] at S
    rw [←mul_sub,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (d.bounded_kernel t T s (Ioc_subset_Icc_self S)) (clip_difference f g s)
      (abs_nonneg _) d.kernelBound_nonneg
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const E
  simpa [Real.norm_eq_abs] using I

theorem physical_source_recovered (d : FeedbackData) (h : Profile) (H : ‖h‖≤1) :
    sourceOf d h=physicalSource d (extension h) := by
  funext t; unfold sourceOf physicalSource; congr 1
  apply intervalIntegral.integral_congr; intro s _
  have B : |extension h s|≤1 := by
    have J:=h.norm_coe_le_norm (projIcc 0 1 zero_le_one s)
    simpa only [Real.norm_eq_abs,extension] using J.trans H
  change d.kernel (t,s)*clipHeight (extension h s)=d.kernel (t,s)*extension h s
  rw [clip_identity B]

#print axioms feedback_data_exists
#print axioms source_difference
#print axioms physical_source_recovered
end AdS4CFT3.DiskQES.Nonlinear
