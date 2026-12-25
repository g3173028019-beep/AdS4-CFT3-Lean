import AdS4CFT3.ThermalQuotientNonlinear

/-! The classical nonlinear boundary equation of state includes the actual
order-α³ coefficient and a uniform O(α⁵) remainder, with a nonzero overlap
and no assumption of analytic dependence on the amplitude. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Set Filter MeasureTheory
open scoped Topology NNReal
noncomputable section

def qCritical (μ:ℝ):ℝ:=3*Real.log 2+Real.log μ
def qDeficit (t:ℝ):ℝ:=t*qBranchCoeff t
def qRobinBranch (μ t:ℝ):ℝ:=qCritical μ-qDeficit t
lemma qSmall_zero:qSmall 0:=by norm_num [qSmall]
lemma qState_zero:qState 0=1:=by simpa using qState_nonlinear qSmall_zero
lemma qBranchCoeff_zero:qBranchCoeff 0=qQuarticOverlap:=by
  unfold qBranchCoeff qQuarticOverlap;apply integral_congr_ae;filter_upwards with u;rw[qBranchLoad_eq,qState_zero];change qQuarticDensity u*(1:ℝ)^3=_;ring
lemma qBranchCoeff_int (t:ℝ):IntegrableOn (qBranchLoad t) (Ioo 0 1):=(qBranchLoad_cont t).integrableOn_Icc.mono_set Ioo_subset_Icc_self
lemma qExt_tube {t:ℝ}(T:qSmall t)(u:ℝ):qEvaluate (qState t) u∈Icc (3/4:ℝ) (5/4):=qState_interior T ⟨qClamp u,qClamp_mem u⟩
lemma qCoeff_lower {t:ℝ}(T:qSmall t):(27/64:ℝ)*qQuarticOverlap≤qBranchCoeff t:=by
  unfold qQuarticOverlap qBranchCoeff;rw[←integral_const_mul]
  apply integral_mono_ae (qQuartic_integrable.const_mul _) (qBranchCoeff_int t);filter_upwards with u
  rw[qBranchLoad_eq,mul_comm];apply mul_le_mul_of_nonneg_left _ (qD_nonneg u)
  have A:=qExt_tube T u;calc
    (27/64:ℝ)=(3/4:ℝ)^3:=by norm_num
    _≤_:=pow_le_pow_left₀ (by norm_num) A.1 3
lemma qCoeff_pos {t:ℝ}(T:qSmall t):0<qBranchCoeff t:=(mul_pos (by norm_num) qQuartic_positive).trans_le (qCoeff_lower T)
lemma qCoeff_lip {s t:ℝ}(S:qSmall s)(T:qSmall t):|qBranchCoeff s-qBranchCoeff t|≤56*qQuarticOverlap*qOperatorCap*|s-t|:=by
  let δ:=dist (qState s) (qState t)
  have M:|qBranchCoeff s-qBranchCoeff t|≤(7*δ)*qQuarticOverlap:=by
    unfold qBranchCoeff qQuarticOverlap;rw[←integral_sub (qBranchCoeff_int s) (qBranchCoeff_int t),←Real.norm_eq_abs,←integral_const_mul]
    apply norm_integral_le_of_norm_le (qQuartic_integrable.const_mul _);filter_upwards with u
    rw[Real.norm_eq_abs,qBranchLoad_eq,qBranchLoad_eq,←mul_sub,abs_mul,abs_of_nonneg (qD_nonneg _),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (qD_nonneg _)
    have U(v:ℝ)(V:qSmall v):qEvaluate (qState v) u∈Icc (1/2:ℝ) (3/2):=by have H:=qExt_tube V u;constructor <;> linarith [H.1,H.2]
    have L:=qCub_lip (qEvaluate (qState s) u) (qEvaluate (qState t) u);rw[qClip_eq (U s S),qClip_eq (U t T)] at L
    apply L.trans;unfold δ;rw[dist_eq_norm];exact mul_le_mul_of_nonneg_left ((qState s-qState t).norm_coe_le_norm ⟨qClamp u,qClamp_mem _⟩) (by norm_num)
  have H:=qState_lipschitz S T
  calc
    _≤(7*δ)*qQuarticOverlap:=M
    _≤(7*(8*qOperatorCap*|s-t|))*qQuarticOverlap:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) qQuartic_positive.le
    _=_:=by ring
lemma qCoeff_cont_small:ContinuousOn qBranchCoeff {t|qSmall t}:=by
  apply (LipschitzOnWith.of_dist_le_mul (K:=⟨56*qQuarticOverlap*qOperatorCap,by positivity [qQuartic_positive,qOperatorCap_pos]⟩) ?_).continuousOn
  intro s S t T;rw[Real.dist_eq,Real.dist_eq];exact qCoeff_lip S T
lemma qSmall_nhds:{t|qSmall t}∈𝓝 (0:ℝ):=by
  have C:Continuous (fun t:ℝ=>|t| * qOperatorCap):=continuous_abs.mul continuous_const
  filter_upwards[C.continuousAt.tendsto.eventually_lt_const (show |(0:ℝ)| * qOperatorCap<1/16 by norm_num)] with x H;exact H.le
lemma qCoeff_critical:Tendsto qBranchCoeff (𝓝 0) (𝓝 qQuarticOverlap):=qBranchCoeff_zero ▸ (qCoeff_cont_small.continuousAt qSmall_nhds).tendsto
theorem landau_boundary_equation (μ α t:ℝ):qBeta μ α t=α*qRobinBranch μ t:=by unfold qBeta qRobinBranch qCritical qDeficit;ring
theorem landau_remainder (μ t:ℝ)(T:qSmall t):
    |qRobinBranch μ t-(qCritical μ-t*qQuarticOverlap)|≤(56*qQuarticOverlap*qOperatorCap)*t^2:=by
  have C:=qCoeff_lip T qSmall_zero;rw[qBranchCoeff_zero,sub_zero] at C
  unfold qRobinBranch qDeficit;rw[show qCritical μ-t*qBranchCoeff t-(qCritical μ-t*qQuarticOverlap)= -t*(qBranchCoeff t-qQuarticOverlap) by ring,abs_mul,abs_neg]
  calc
    _≤|t| * ((56*qQuarticOverlap*qOperatorCap)*|t|):=mul_le_mul_of_nonneg_left C (abs_nonneg _)
    _=_:=by rw[←mul_assoc,mul_comm |t|,mul_assoc,←sq_abs];ring
theorem landau_quadratic_germ (μ g:ℝ):
    Tendsto (fun α:ℝ=>(qCritical μ-qRobinBranch μ (g*α^2))/α^2) (𝓝[≠]0) (𝓝 (g*qQuarticOverlap)):=by
  have A:Tendsto (fun α:ℝ=>g*α^2) (𝓝[≠]0) (𝓝 0):=by simpa [Pi.mul_def,Pi.pow_def] using ((continuous_const.mul (continuous_id.pow 2)).continuousAt (x:=(0:ℝ))).continuousWithinAt.tendsto (s:={0}ᶜ)
  apply ((qCoeff_critical.comp A).const_mul g).congr';filter_upwards[self_mem_nhdsWithin] with α U
  have N:α≠0:=U;unfold qRobinBranch qDeficit;dsimp;field_simp[N];ring
#print axioms landau_remainder
#print axioms landau_quadratic_germ
end
end AdS4CFT3.Scalar.Thermal
