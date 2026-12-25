import AdS4CFT3.DiskQESAngularFiniteLeadingQuartic

/-!
# Actual quartic area expansion on a varying leading feedback gradient

The ε² shape contributes a change εk to the rescaled gradient.
Both h and k are leading compact-source Green graphs and have
bounded quadratic energy. The exact rationalized quartic
difference can therefore be integrated by dominated convergence
for this varying gradient. Its geometric coefficient is the
true full mixed quartic of h, not an independent-mode value.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT Angular
local instance feedbackBaseFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def feedbackBaseR (p r : ℝ×ℝ→ℝ) (eps : ℝ) (x : ℝ×ℝ) := p x+eps*r x

def feedbackBaseArea (p q r s : ℝ×ℝ→ℝ) (eps : ℝ) :=
  fullAreaDefect (feedbackBaseR p r eps) (feedbackBaseR q s eps) eps

theorem feedback_base_quad_integrable {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure) (eps : ℝ):
    Integrable (fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps)) diskMeasure := by
  have H : fullQuad (fun x=>eps*r x) (fun x=>eps*s x)=fun x=>eps^2*fullQuad r s x:=by
    funext x;unfold fullQuad quadratic;ring
  have K:Integrable (fullQuad (fun x=>eps*r x) (fun x=>eps*s x)) diskMeasure:=H.symm ▸ (J.const_mul (eps^2))
  have B:=corrected_quad_integrable P Q (R.const_mul eps) (S.const_mul eps) I K 1
  change Integrable (fullQuad (fun x=>p x+eps*r x) (fun x=>q x+eps*s x)) diskMeasure
  simpa only [one_pow,one_mul,feedbackBaseR] using B

theorem feedback_base_quad_bound {p q r s : ℝ×ℝ→ℝ} {C D : ℝ} (C0 : 0≤C) (D0 : 0≤D)
    (B : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad p q x≤C)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad r s x≤D)
    {eps : ℝ} (Z : |eps|≤1) {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps) x≤2*(C+D) := by
  have A:=quadratic_add_bound X (p x) (q x) (eps*r x) (eps*s x)
  have H:quadratic x.1 (eps*r x) (eps*s x)=eps^2*quadratic x.1 (r x) (s x):=by unfold quadratic;ring
  have W:eps^2≤1:=by rw [←sq_abs];nlinarith only [Z,abs_nonneg eps]
  have V0:=quadratic_nonneg (Ioo_subset_Icc_self X) (r x) (s x)
  have V:=mul_le_mul_of_nonneg_right W V0
  have C1:=B x X
  have D1:=E x X
  unfold fullQuad at C1 D1 ⊢
  unfold feedbackBaseR
  rw [H] at A
  nlinarith only [A,V,C1,D1]

theorem feedback_base_exact_quartic_limit {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    {C D : ℝ} (C0 : 0≤C) (D0 : 0≤D)
    (B : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad p q x≤C)
    (E : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→fullQuad r s x≤D):
    Tendsto (fun eps:ℝ=>(feedbackBaseArea p q r s eps-
      eps^2*(∫x,fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps) x ∂diskMeasure))/eps^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (-(∫x,fullQuartic p q x ∂diskMeasure))) := by
  let UQ:=fun eps=>fullQuad (feedbackBaseR p r eps) (feedbackBaseR q s eps)
  let V:=fun eps=>fullQuartic (feedbackBaseR p r eps) (feedbackBaseR q s eps)
  let F:=fun eps (x:ℝ×ℝ)=>dampedQuartic eps x.1 (UQ eps x) (V eps x)
  have KI (eps:ℝ):Integrable (UQ eps) diskMeasure:=feedback_base_quad_integrable P Q R S I J eps
  have M (eps:ℝ):AEMeasurable (V eps) diskMeasure:=by
    have A:AEMeasurable (fun x:ℝ×ℝ=>ang x.1) diskMeasure:=(by unfold ang;fun_prop:Measurable (fun x:ℝ×ℝ=>ang x.1)).aemeasurable
    have X:AEMeasurable (fun x:ℝ×ℝ=>x.1) diskMeasure:=measurable_fst.aemeasurable
    have L:AEMeasurable (feedbackBaseR p r eps) diskMeasure:=P.add (R.const_mul eps)
    have N:AEMeasurable (feedbackBaseR q s eps) diskMeasure:=Q.add (S.const_mul eps)
    unfold V fullQuartic quartic K;fun_prop
  have H:Tendsto (fun eps:ℝ=>∫x,F eps x ∂diskMeasure) (𝓝 (0:ℝ)) (𝓝 (∫x,-fullQuartic p q x ∂diskMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun _=> (2*(C+D))^2/2)
    · exact Eventually.of_forall fun eps=>((damped_quartic_cont eps).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk ((KI eps).aestronglyMeasurable.aemeasurable.prodMk (M eps)))).aestronglyMeasurable
    · have W : ∀ᶠ eps:ℝ in 𝓝 0,|eps|<1:=
        (isOpen_lt continuous_abs (continuous_const (y:=(1:ℝ)))).mem_nhds (show (0:ℝ)∈{x:ℝ | |x|<1} by norm_num)
      filter_upwards [W] with eps Z
      filter_upwards [ae_actual_depth] with x X
      have P0:0≤UQ eps x:=quadratic_nonneg (Ioo_subset_Icc_self X) _ _
      have Q0:0≤V eps x:=quartic_nonneg _ _
      have A:=damped_quartic_bound P0 Q0 eps x.1
      have D1:UQ eps x≤2*(C+D):=feedback_base_quad_bound C0 D0 B E Z.le X
      have E1:V eps x=x.1^2*(UQ eps x)^2/2:=actual_quad_quartic_relation X _ _
      have T1:x.1^2≤1:=pow_le_one₀ X.1.le X.2.le
      have W1: (UQ eps x)^2≤(2*(C+D))^2:=(sq_le_sq₀ P0 (by positivity)).mpr D1
      apply A.trans
      rw [E1]
      nlinarith only [W1,mul_le_mul_of_nonneg_right T1 (sq_nonneg (UQ eps x))]
    · exact integrable_const _
    · filter_upwards [ae_actual_depth] with x X
      have A:Continuous (fun eps:ℝ=>UQ eps x):=by unfold UQ fullQuad quadratic feedbackBaseR;fun_prop
      have B0:Continuous (fun eps:ℝ=>V eps x):=by unfold V fullQuartic quartic feedbackBaseR K;fun_prop
      have D0:Continuous (fun eps:ℝ=>sqrt (1+2*eps^2*x.1^2*UQ eps x)):=by fun_prop
      have C1:Continuous (fun eps:ℝ=>F eps x):=by
        unfold F dampedQuartic
        apply (B0.const_mul (-4)).div ((continuous_const.add D0).pow 2)
        intro eps;exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)))
      have L:=C1.continuousAt.tendsto (x:=(0:ℝ))
      change Tendsto (fun eps=>F eps x) _ (𝓝 (F 0 x)) at L
      have Z:F 0 x= -fullQuartic p q x:=by unfold F V feedbackBaseR;rw [damped_quartic_zero];simp
      rwa [Z] at L
  rw [integral_neg] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with eps Y
  have O:eps≠0:=by simpa using Y
  have D2:feedbackBaseArea p q r s eps-eps^2*(∫x,UQ eps x ∂diskMeasure)=eps^4*(∫x,F eps x ∂diskMeasure):=by
    unfold feedbackBaseArea fullAreaDefect
    rw [←integral_const_mul,←integral_sub (exact_full_area_integrable (KI eps) eps) ((KI eps).const_mul _),←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_actual_depth] with x X
    exact exact_quartic_difference X _ _ eps
  change _=(feedbackBaseArea p q r s eps-eps^2*(∫x,UQ eps x ∂diskMeasure))/eps^4
  rw [D2];field_simp [O]

#print axioms feedback_base_exact_quartic_limit
end AdS4CFT3.DiskQES.Harmonic
