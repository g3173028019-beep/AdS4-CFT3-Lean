import AdS4CFT3.DiskBlackBraneFoldedSupport

/-!
# Integrating a subcalibration through vertical turning points

At a fold the derivative of a projected sheet may be infinite even when
the immersed surface is smooth. The estimate therefore does not impose
bounded projected slopes at either endpoint. Only absolute integrability
of actual area, continuity of heights and work, and derivatives strictly
inside the interval enter the fundamental theorem. No differentiability
of a family of surfaces in a deformation parameter is necessary.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem integrate_work_lower {a b : ℝ} {d W : ℝ→ℝ} (ab : a≤b)
    (I : IntervalIntegrable d volume a b) (C : ContinuousOn d (Ioo a b)) (T : ContinuousOn W (Icc a b))
    (D : ∀x∈Ioo a b,∃w,0≤d x+w ∧ HasDerivAt W w x) :
    0≤(∫x in a..b,d x)+W b-W a := by
  let F (x : ℝ) := (∫q in a..x,d q)+W x
  have hI : IntegrableOn d (Icc a b) := (intervalIntegrable_iff_integrableOn_Icc_of_le ab).mp I
  have hIu : IntegrableOn d (uIcc a b) := by rwa [uIcc_of_le ab]
  have cI : ContinuousOn (fun t=>∫x in a..t,d x) (Icc a b) := by
    simpa only [uIcc_of_le ab] using intervalIntegral.continuousOn_primitive_interval hIu
  have cF : ContinuousOn F (Icc a b) := cI.add T
  have J (x : ℝ) (hx : x∈Ioo a b) : ∃e,0≤e ∧ HasDerivAt F e x := by
    obtain ⟨w,P,Q⟩ := D x hx
    have ix : IntervalIntegrable d volume a x := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le).mpr
      (hI.mono_set (Icc_subset_Icc_right hx.2.le))
    exact ⟨_,P,(intervalIntegral.integral_hasDerivAt_right ix
      (C.stronglyMeasurableAtFilter isOpen_Ioo x hx) (C.continuousAt (Ioo_mem_nhds hx.1 hx.2))).fun_add Q⟩
  have M : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cF
    · intro x hx; rw [interior_Icc] at hx; obtain ⟨_,_,E⟩ := J x hx; exact E.differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx; obtain ⟨e,P,E⟩ := J x hx; rwa [E.deriv]
  have V := M (show a∈Icc a b from ⟨le_rfl,ab⟩) (show b∈Icc a b from ⟨ab,le_rfl⟩) ab
  simp only [F,intervalIntegral.integral_same,zero_add] at V
  linarith only [V]

namespace SheetStack
variable {X : Type*}

theorem signed_cont (t : SheetStack X) {f : X→ℝ→ℝ} {I : Set ℝ} (C : ∀i,ContinuousOn (f i) I) :
    ContinuousOn (fun x=>t.signed fun i=>f i x) I := by
  induction t with
  | single i => exact C i
  | prepend i j t K => exact ((C i).sub (C j)).add K

theorem unsigned_cont (t : SheetStack X) {f : X→ℝ→ℝ} {I : Set ℝ} (C : ∀i,ContinuousOn (f i) I) :
    ContinuousOn (fun x=>t.unsigned fun i=>f i x) I := by
  induction t with
  | single i => exact C i
  | prepend i j t K => exact ((C i).add (C j)).add K

theorem reversed_cont (t : SheetStack X) {f : X→ℝ→ℝ} {I : Set ℝ} (C : ∀i,ContinuousOn (f i) I) :
    ContinuousOn (fun x=>t.reversed fun i=>f i x) I := by
  induction t with
  | single _ => exact continuousOn_const
  | prepend i j t K => exact (C j).add K

theorem unsigned_integrable (t : SheetStack X) {f : X→ℝ→ℝ} {a b : ℝ}
    (I : ∀i,IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x=>t.unsigned fun i=>f i x) volume a b := by
  induction t with
  | single i => exact I i
  | prepend i j t K => exact ((I i).add (I j)).add K

theorem signed_d (t : SheetStack X) {f : X→ℝ→ℝ} {g : X→ℝ} {x : ℝ} (D : ∀i, HasDerivAt (f i) (g i) x) :
    HasDerivAt (fun y=>t.signed fun i=>f i y) (t.signed g) x := by
  induction t with
  | single i => exact D i
  | prepend i j t K => exact ((D i).fun_sub (D j)).fun_add K

end SheetStack
#print axioms integrate_work_lower
end AdS4CFT3.DiskThermal.BlackBrane
