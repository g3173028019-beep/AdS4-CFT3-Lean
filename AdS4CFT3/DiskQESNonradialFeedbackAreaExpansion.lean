import AdS4CFT3.DiskQESNonradialFeedbackAreaCorrection

/-!
# Actual full nonradial feedback area coefficient through order four

For the three-coefficient physical gradient εh+ε²k+ε³l,
the area finite defect has expansion
ε² Q(h)+ε³ Cross(h,k)+ε⁴[Q(k)+Cross(h,l)−P(h)]+o(ε⁴).
The geometric quartic term follows from genuine varying
gradient dominated convergence and the cubic correcting
term from the actual rationalized area difference. Thus
only quadratic energy is needed for l, rather than
assuming its full quartic density integrable.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT Angular

theorem feedback_base_quad_integral_exact {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure) (eps : ℝ):
    (∫x,fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps) x ∂diskMeasure)=
      (∫x,fullQuad p q x ∂diskMeasure)+eps*(∫x,fullCross p q r s x ∂diskMeasure)+eps^2*(∫x,fullQuad r s x ∂diskMeasure) := by
  have A:=full_cross_integrable P Q R S I J
  have H:fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps)=
      fun x=>fullQuad p q x+eps*fullCross p q r s x+eps^2*fullQuad r s x:=by
    funext x;unfold feedbackBaseR fullQuad fullCross crossDensity quadratic;ring
  have B:Integrable (fun x=>fullQuad p q x+eps*fullCross p q r s x) diskMeasure:=I.add (A.const_mul eps)
  rw [H,integral_add B (J.const_mul (eps^2)),integral_add I (A.const_mul eps)]
  simp_rw [integral_const_mul]

theorem feedback_full_area_expansion {p q r s a b : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (A : AEMeasurable a diskMeasure) (B : AEMeasurable b diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (L : Integrable (fullQuad a b) diskMeasure)
    {C D : ℝ} (C0 : 0≤C) (D0 : 0≤D)
    (HC : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad p q x≤C)
    (HD : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad r s x≤D):
    Tendsto (fun eps:ℝ=>(feedbackFullArea p q r s a b eps-
      eps^2*(∫x,fullQuad p q x ∂diskMeasure)-
      eps^3*(∫x,fullCross p q r s x ∂diskMeasure))/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 ((∫x,fullQuad r s x ∂diskMeasure)+
        (∫x,fullCross p q a b x ∂diskMeasure)-(∫x,fullQuartic p q x ∂diskMeasure))) := by
  have E:=feedback_base_exact_quartic_limit P Q R S I J C0 D0 HC HD
  have F:=feedback_area_correction_quot_limit P Q R S A B I J L
  have H:=(E.add F).const_add (∫x,fullQuad r s x ∂diskMeasure)
  rw [show (∫x,fullQuad r s x ∂diskMeasure)+(-(∫x,fullQuartic p q x ∂diskMeasure)+(∫x,fullCross p q a b x ∂diskMeasure))=
    (∫x,fullQuad r s x ∂diskMeasure)+(∫x,fullCross p q a b x ∂diskMeasure)-(∫x,fullQuartic p q x ∂diskMeasure) by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with eps Z
  have O:eps≠0:=by simpa using Z
  rw [feedback_base_quad_integral_exact P Q R S I J eps]
  field_simp [O] <;>ring

#print axioms feedback_base_quad_integral_exact
#print axioms feedback_full_area_expansion
end AdS4CFT3.DiskQES.Harmonic
