import AdS4CFT3.DiskQESNonradialWeakFeedbackQuartic
import AdS4CFT3.DiskQESNonradialFeedbackAreaExpansion

/-!
# Actual full feedback area expansion for finite-energy second and third corrections

The improved physical quartic domination needs only the
leading quartic and two genuine correcting quadratic
energies. Combining with the exact third-shape cross
correction gives the actual nonlinear area expansion
through order four, even when neither correcting shape
has finite quartic energy or a classical pointwise graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic

theorem weak_feedback_full_area_expansion {p q r s a b : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (A : AEMeasurable a diskMeasure) (B : AEMeasurable b diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (L : Integrable (fullQuad a b) diskMeasure) (V : Integrable (fullQuartic p q) diskMeasure):
    Tendsto (fun eps:ℝ=>(feedbackFullArea p q r s a b eps-
      eps^2*(∫x,fullQuad p q x ∂diskMeasure)-
      eps^3*(∫x,fullCross p q r s x ∂diskMeasure))/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 ((∫x,fullQuad r s x ∂diskMeasure)+
        (∫x,fullCross p q a b x ∂diskMeasure)-(∫x,fullQuartic p q x ∂diskMeasure))) := by
  have E:=weak_feedback_base_exact_quartic_limit P Q R S I J V
  have F:=feedback_area_correction_quot_limit P Q R S A B I J L
  have H:=(E.add F).const_add (∫x,fullQuad r s x ∂diskMeasure)
  rw [show (∫x,fullQuad r s x ∂diskMeasure)+(-(∫x,fullQuartic p q x ∂diskMeasure)+(∫x,fullCross p q a b x ∂diskMeasure))=
    (∫x,fullQuad r s x ∂diskMeasure)+(∫x,fullCross p q a b x ∂diskMeasure)-(∫x,fullQuartic p q x ∂diskMeasure) by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have O:eps≠0:=by simpa using Z
  rw [feedback_base_quad_integral_exact P Q R S I J eps]
  field_simp [O] <;>ring

#print axioms weak_feedback_full_area_expansion
end AdS4CFT3.DiskQES.Harmonic
