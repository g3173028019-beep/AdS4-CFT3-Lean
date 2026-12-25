import AdS4CFT3.DiskQESNonradialFeedbackBaseQuartic

/-!
# Actual cubic feedback area correction with varying leading gradient

The cubic feedback shape has finite quadratic energy, but
need not have finite quartic energy. The exact rationalized
area difference between εh+ε²k+ε³l and εh+ε²k is divided by
ε⁴. Its integrable domination uses only the three true
quadratic energies, and its limit is the full measured
cross term of h with l. This avoids imposing a spurious
quartic estimate on the generally noncompact correcting
graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT Angular

def feedbackFullR (p r a : ℝ×ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) := p x+eps*r x+eps^2*a x

def feedbackFullArea (p q r s a b : ℝ×ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (feedbackFullR p r a eps) (feedbackFullR q s b eps) eps

theorem feedback_full_quad_integrable {p q r s a b : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (A : AEMeasurable a diskMeasure) (B : AEMeasurable b diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (L : Integrable (fullQuad a b) diskMeasure) (eps : ℝ):
    Integrable (fullQuad (feedbackFullR p r a eps) (feedbackFullR q s b eps)) diskMeasure :=
  corrected_quad_integrable (P.add (R.const_mul eps)) (Q.add (S.const_mul eps)) A B
    (feedback_base_quad_integrable P Q R S I J eps) L eps

theorem feedback_area_correction_quot_limit {p q r s a b : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (A : AEMeasurable a diskMeasure) (B : AEMeasurable b diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (L : Integrable (fullQuad a b) diskMeasure):
    Tendsto (fun eps:ℝ=>(feedbackFullArea p q r s a b eps-feedbackBaseArea p q r s eps)/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫x,fullCross p q a b x ∂diskMeasure)) := by
  let F:=fun eps (x:ℝ×ℝ)=>areaCorrectionQuot eps x.1 (feedbackBaseR p r eps x) (feedbackBaseR q s eps x) (a x) (b x)
  have H:Tendsto (fun eps:ℝ=>∫x,F eps x ∂diskMeasure) (𝓝 (0:ℝ))
      (𝓝 (∫x,fullCross p q a b x ∂diskMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun x=>2*fullQuad p q x+2*fullQuad r s x+2*fullQuad a b x)
    · exact Eventually.of_forall fun eps=>(correction_quot_measurable (P.add (R.const_mul eps))
        (Q.add (S.const_mul eps)) A B eps).aestronglyMeasurable
    · have W : ∀ᶠ eps:ℝ in 𝓝 0,|eps|<1:=
        (isOpen_lt continuous_abs (continuous_const (y:=(1:ℝ)))).mem_nhds (show (0:ℝ)∈{x:ℝ | |x|<1} by norm_num)
      filter_upwards [W] with eps Z
      filter_upwards [ae_actual_depth] with x X
      have E:=correction_quot_bound X Z.le (feedbackBaseR p r eps x) (feedbackBaseR q s eps x) (a x) (b x)
      have H:=quadratic_add_bound X (p x) (q x) (eps*r x) (eps*s x)
      have K:quadratic x.1 (eps*r x) (eps*s x)=eps^2*quadratic x.1 (r x) (s x):=by unfold quadratic;ring
      have W:eps^2≤1:=by rw [←sq_abs];nlinarith only [Z.le,abs_nonneg eps]
      have V:=mul_le_mul_of_nonneg_right W (quadratic_nonneg (Ioo_subset_Icc_self X) (r x) (s x))
      unfold feedbackBaseR at E
      unfold F fullQuad feedbackBaseR
      rw [K] at H
      linarith only [E,H,V]
    · exact ((I.const_mul 2).add (J.const_mul 2)).add (L.const_mul 2)
    · filter_upwards [ae_actual_depth] with x X
      have C:Continuous (fun eps:ℝ=>2*crossDensity x.1 (feedbackBaseR p r eps x) (feedbackBaseR q s eps x) (a x) (b x)+
        2*eps^2*quadratic x.1 (a x) (b x)):=by unfold crossDensity quadratic feedbackBaseR;fun_prop
      have D:Continuous (fun eps:ℝ=>gramRoot x.1 (eps*feedbackBaseR p r eps x+eps^3*a x) (eps*feedbackBaseR q s eps x+eps^3*b x)+
        gramRoot x.1 (eps*feedbackBaseR p r eps x) (eps*feedbackBaseR q s eps x)):=by unfold gramRoot K feedbackBaseR;fun_prop
      have E:Continuous (fun eps:ℝ=>F eps x):=C.div D (fun eps=>(add_pos (root_pos X _ _) (root_pos X _ _)).ne')
      have H:=E.continuousAt.tendsto (x:=(0:ℝ))
      change Tendsto _ _ (𝓝 (F 0 x)) at H
      have Z:F 0 x=fullCross p q a b x:=by unfold F feedbackBaseR fullCross;rw [correction_quot_zero];simp
      rwa [Z] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have O:eps≠0:=by simpa using E
  have D:feedbackFullArea p q r s a b eps-feedbackBaseArea p q r s eps=eps^4*(∫x,F eps x ∂diskMeasure):=by
    unfold feedbackFullArea feedbackBaseArea fullAreaDefect
    rw [←integral_sub (exact_full_area_integrable (feedback_full_quad_integrable P Q R S A B I J L eps) eps)
      (exact_full_area_integrable (feedback_base_quad_integrable P Q R S I J eps) eps),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    have U:eps*feedbackFullR p r a eps x=eps*feedbackBaseR p r eps x+eps^3*a x:=by unfold feedbackFullR feedbackBaseR;ring
    have V:eps*feedbackFullR q s b eps x=eps*feedbackBaseR q s eps x+eps^3*b x:=by unfold feedbackFullR feedbackBaseR;ring
    rw [U,V];exact exact_area_correction X eps _ _ _ _
  rw [D];field_simp [O]

#print axioms feedback_full_quad_integrable
#print axioms feedback_area_correction_quot_limit
end AdS4CFT3.DiskQES.Harmonic
