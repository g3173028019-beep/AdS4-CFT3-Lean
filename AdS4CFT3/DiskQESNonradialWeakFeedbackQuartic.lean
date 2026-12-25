import AdS4CFT3.DiskQESNonradialFeedbackBaseQuartic

/-!
# Exact feedback-area quartic limit with only finite quadratic energy of the second shape

The physical second-order state-feedback shape is only
known to have finite Jacobi energy on the completed
periodic space. A quartic bound on that shape would be
unjustified. The rationalized area defect admits two
complementary bounds: by the quartic density and (for
nonzero coupling) by the quadratic density divided by
coupling squared. Split whether the scaled second-shape
energy exceeds leading energy. This yields a single
integrable bound in the leading quartic and the second
quadratic density, without any regularity or L⁴ assumption
on the second gradients. Hence the genuine quartic
coefficient survives weak feedback.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Harmonic
open AnnularRT Angular

theorem physical_damped_quartic_quadratic_bound {t eps : ℝ} (T : t∈Ioo (0:ℝ) 1) (E : eps≠0) (p q : ℝ):
    ‖dampedQuartic eps t (quadratic t p q) (quartic t p q)‖≤quadratic t p q/eps^2 := by
  let Q:=quadratic t p q
  let P:=quartic t p q
  let D:=dampedQuartic eps t Q P
  have Q0:0≤Q:=quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  have P0:0≤P:=quartic_nonneg _ _
  have D0:D≤0:=by unfold D dampedQuartic;exact div_nonpos_of_nonpos_of_nonneg (by linarith only [P0]) (sq_nonneg _)
  have A:=exact_quartic_difference T p q eps
  have L:0≤subDensity t (eps*p) (eps*q):=by
    rw [area_damped T]
    exact mul_nonneg (sq_nonneg _) (damping_bounds Q0 eps t).1
  have F:subDensity t (eps*p) (eps*q)=eps^2*(Q+eps^2*D):=by
    change subDensity t (eps*p) (eps*q)-eps^2*Q=eps^4*D at A
    linarith only [A,show eps^2*(Q+eps^2*D)=eps^2*Q+eps^4*D by ring]
  rw [F] at L
  have E0:0<eps^2:=sq_pos_of_ne_zero E
  have B:0≤Q+eps^2*D:=nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using L) E0
  change ‖D‖≤Q/eps^2
  rw [Real.norm_of_nonpos D0]
  apply (le_div_iff₀ E0).mpr
  linarith only [B]

theorem weak_feedback_quartic_domination {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (p q r s eps : ℝ):
    ‖dampedQuartic eps t (quadratic t (p+eps*r) (q+eps*s)) (quartic t (p+eps*r) (q+eps*s))‖≤
      16*quartic t p q+4*quadratic t r s := by
  let Q:=quadratic t p q
  let R:=quadratic t r s
  let U:=quadratic t (p+eps*r) (q+eps*s)
  let P:=quartic t p q
  let V:=quartic t (p+eps*r) (q+eps*s)
  have Q0:0≤Q:=quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  have R0:0≤R:=quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  have U0:0≤U:=quadratic_nonneg (Ioo_subset_Icc_self T) _ _
  have P0:0≤P:=quartic_nonneg _ _
  have UL:U≤2*Q+2*eps^2*R:=by
    have L:=quadratic_add_bound T p q (eps*r) (eps*s)
    have K:quadratic t (eps*r) (eps*s)=eps^2*R:=by unfold R quadratic;ring
    unfold U Q
    rw [K] at L
    linarith only [L]
  by_cases A:eps^2*R≤Q
  · have UB:U≤4*Q:=by linarith only [UL,A]
    have U2:U^2≤(4*Q)^2:=(sq_le_sq₀ U0 (mul_nonneg (by norm_num) Q0)).mpr UB
    have EP:P=t^2*Q^2/2:=actual_quad_quartic_relation T p q
    have EV:V=t^2*U^2/2:=actual_quad_quartic_relation T (p+eps*r) (q+eps*s)
    have V0:0≤V:=quartic_nonneg _ _
    have D:=damped_quartic_bound U0 V0 eps t
    have H:V≤16*P:=by rw [EV,EP];nlinarith only [mul_le_mul_of_nonneg_left U2 (sq_nonneg t)]
    exact D.trans (by linarith only [H,R0])
  · have K:eps≠0:=by intro E;apply A;rw [E,zero_pow (by norm_num),zero_mul];exact Q0
    have UB:U≤4*eps^2*R:=by linarith only [UL,lt_of_not_ge A]
    have E0:0<eps^2:=sq_pos_of_ne_zero K
    have D:=physical_damped_quartic_quadratic_bound T K (p+eps*r) (q+eps*s)
    have L:U/eps^2≤4*R:=(div_le_iff₀ E0).mpr (by nlinarith only [UB])
    exact D.trans (L.trans (by linarith only [P0]))

theorem weak_feedback_base_exact_quartic_limit {p q r s : ℝ×ℝ→ℝ}
    (P : AEMeasurable p diskMeasure) (Q : AEMeasurable q diskMeasure)
    (R : AEMeasurable r diskMeasure) (S : AEMeasurable s diskMeasure)
    (I : Integrable (fullQuad p q) diskMeasure) (J : Integrable (fullQuad r s) diskMeasure)
    (V0 : Integrable (fullQuartic p q) diskMeasure):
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
    apply tendsto_integral_filter_of_dominated_convergence (F:=F) (fun x=>16*fullQuartic p q x+4*fullQuad r s x)
    · exact Eventually.of_forall fun eps=>((damped_quartic_cont eps).measurable.comp_aemeasurable
        (measurable_fst.aemeasurable.prodMk ((KI eps).aestronglyMeasurable.aemeasurable.prodMk (M eps)))).aestronglyMeasurable
    · exact Eventually.of_forall fun eps=>by
        filter_upwards [ae_actual_depth] with x X
        exact weak_feedback_quartic_domination X (p x) (q x) (r x) (s x) eps
    · exact (V0.const_mul 16).add (J.const_mul 4)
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

#print axioms weak_feedback_quartic_domination
#print axioms weak_feedback_base_exact_quartic_limit
end AdS4CFT3.DiskQES.Harmonic
