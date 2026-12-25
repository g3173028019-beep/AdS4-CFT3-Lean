import AdS4CFT3.DiskQESNonlinearFeedbackContraction

/-!
# Physical regular QES with arbitrary continuous nonlocal quadratic entropy force

The Banach fixed point of the clipped map lies inside its physical
height range, so the kernel in its entropy force is the original
unclipped kernel. Recover the genuine nonlinear sourced radial
equation with both physical endpoints. In the small fixed-boundary
graph chart every other regular solution obeying the same height
bound coincides with this one.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.DiskQES.Nonlinear

def physicalHeight {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :=
  extension (feedbackProfile S)
def physicalGradient {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :=
  nonlinearSlope eps (sourceOf d (feedbackProfile S))

theorem fixed_physical_shape {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {t : ℝ} (T : t∈Icc (0:ℝ) 1) :
    physicalHeight S t=nonlinearShape eps (sourceOf d (feedbackProfile S)) t := by
  have E:=congrArg (fun p : Profile=>p ⟨t,T⟩) (feedback_fixed S).symm
  unfold physicalHeight; rw [extension_at _ T]
  exact E

theorem physical_height_small {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) (t : ℝ) :
    |physicalHeight S t|≤1 := by
  have H:=(feedbackProfile S).norm_coe_le_norm (projIcc 0 1 zero_le_one t)
  simpa only [Real.norm_eq_abs,physicalHeight,extension] using H.trans (physical_height_bound S)

theorem actual_feedback_regular {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps) :
    RegularNonlinear eps (physicalSource d (physicalHeight S)) (physicalHeight S) (physicalGradient S) := by
  have E : sourceOf d (feedbackProfile S)=physicalSource d (physicalHeight S) :=
    physical_source_recovered d (feedbackProfile S) (physical_height_bound S)
  rw [←E]
  have H:=actual_nonlinear_graph (source_cont d (feedbackProfile S)) (feedback_subcritical S (feedbackProfile S))
  refine ⟨(extension_cont _).continuousOn,H.gradient,?_,H.equation,?_⟩
  · intro t T
    apply (H.derivative t T).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact fixed_physical_shape S (Ioo_subset_Icc_self X)
  · rw [fixed_physical_shape S (by simp),anchored_shape]

theorem physical_source_on_closed {d : FeedbackData} {h : ℝ→ℝ}
    (C : ContinuousOn h (Icc (0:ℝ) 1)) (H : ∀t∈Icc (0:ℝ) 1, |h t|≤1) :
    let p : Profile:=⟨fun t=>h t,C.restrict⟩
    sourceOf d p=physicalSource d h := by
  let p : Profile:=⟨fun t=>h t,C.restrict⟩
  have P : ‖p‖≤1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun t=>by
    change ‖h t.val‖≤1
    simpa only [Real.norm_eq_abs] using H t t.2
  change sourceOf d p=physicalSource d h
  rw [physical_source_recovered d p P]
  funext t; unfold physicalSource; congr 1
  apply intervalIntegral.integral_congr; intro s S
  rw [uIcc_of_le zero_le_one] at S
  change d.kernel (t,s)*extension p s=d.kernel (t,s)*h s
  rw [extension_at p S]
  rfl

theorem physical_feedback_unique {d : FeedbackData} {eps : ℝ} (S : SmallCoupling d eps)
    {h g : ℝ→ℝ} (H : RegularNonlinear eps (physicalSource d h) h g)
    (B : ∀t∈Icc (0:ℝ) 1, |h t|≤1) :
    ∀t∈Icc (0:ℝ) 1,h t=physicalHeight S t := by
  let p : Profile:=⟨fun t=>h t,H.height.restrict⟩
  have E : sourceOf d p=physicalSource d h:=physical_source_on_closed H.height B
  have R : RegularNonlinear eps (sourceOf d p) h g := by rw [E]; exact H
  have F : feedbackStep S p=p := by
    ext t
    change nonlinearShape eps (sourceOf d p) t.val=h t.val
    exact (nonlinear_unique_shape (source_cont d p) R t.2).symm
  have Q : p=feedbackProfile S := (feedback_contracting S).fixedPoint_unique F
  intro t T; unfold physicalHeight
  rw [extension_at _ T,←Q]; rfl

theorem exact_nonlocal_feedback_existence (d : FeedbackData) :
    ∃δ>0,∀eps∈Ioo (0:ℝ) δ, ∃h g,
      Continuous h ∧ (∀t∈Icc (0:ℝ) 1, |h t|≤1) ∧
      RegularNonlinear eps (physicalSource d h) h g ∧
      (∀h1 g1, RegularNonlinear eps (physicalSource d h1) h1 g1 →
        (∀t∈Icc (0:ℝ) 1, |h1 t|≤1) → ∀t∈Icc (0:ℝ) 1,h1 t=h t) := by
  obtain ⟨δ,D,H⟩:=small_coupling_exists d
  refine ⟨δ,D,?_⟩
  intro eps E
  let S:=H eps E
  exact ⟨physicalHeight S,physicalGradient S,extension_cont _,
    fun t _=>physical_height_small S t,actual_feedback_regular S,
    fun _ _ H B=>physical_feedback_unique S H B⟩

#print axioms actual_feedback_regular
#print axioms physical_feedback_unique
#print axioms exact_nonlocal_feedback_existence
end AdS4CFT3.DiskQES.Nonlinear
