import AdS4CFT3.ScalarEuler

/-! Explicit local polynomial coefficients and uniform cutoff envelopes:
these permit dominated convergence for noncompact frequency packets. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section

private theorem coeff_step (s : ℝ) (n k : ℕ) :
    (counterPolynomial s (n+1)).coeff (k+1)*((k:ℝ)+1)= -(s+n)⁻¹*(counterPolynomial s n).coeff k := by
  have H := congrArg (fun p:ℝ[X] => p.coeff k) (counterPolynomial_derivative s n)
  simpa only [coeff_derivative,coeff_neg,coeff_C_mul,Nat.cast_succ,neg_mul] using H

/-- For every standard order a=s+n the j-th counterterm coefficient is
(−1)^j Γ(a−j)/[j! Γ(a)] for j≤n; the other coefficients vanish. -/
theorem counterPolynomial_coeff {s : ℝ} (hs : 0<s) (n k : ℕ) (hk : k≤n) :
    (counterPolynomial s n).coeff k=(-1:ℝ)^k*Gamma (s+n-k)/((k.factorial:ℝ)*Gamma (s+n)) := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k;simp [counterPolynomial,(Gamma_pos_of_pos hs).ne']
  | succ n ih =>
    let a:=s+n
    have ha : 0<a := by dsimp[a];positivity
    have H : s+((n+1:ℕ):ℝ)=a+1 := by dsimp[a];push_cast;ring
    cases k with
    | zero =>
      rw [show (counterPolynomial s (n+1)).coeff 0=1 by rw [coeff_zero_eq_eval_zero,counterPolynomial_zero]]
      rw [H];simp[(Gamma_pos_of_pos (show 0<a+1 by linarith)).ne']
    | succ k =>
      have h := coeff_step s n k
      rw [ih k (by omega)] at h
      have he : a+1-((k+1:ℕ):ℝ)=a-k := by push_cast;ring
      rw [H,he,pow_succ,Nat.factorial_succ,Gamma_add_one ha.ne'];push_cast
      change (counterPolynomial s (n+1)).coeff (k+1)*((k:ℝ)+1)= -a⁻¹*((-1:ℝ)^k*Gamma (a-k)/((k.factorial:ℝ)*Gamma a)) at h
      field_simp [ha.ne',(Gamma_pos_of_pos ha).ne'] at h ⊢
      linarith

theorem counterPolynomial_coeff_above (s : ℝ) (n k : ℕ) (hk : n<k) : (counterPolynomial s n).coeff k=0 := by
  induction n generalizing k with
  | zero => simp [counterPolynomial,coeff_one,show k≠0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have H := coeff_step s n k
      rw [ih k (by omega),mul_zero] at H
      exact (mul_eq_zero.mp H).resolve_right (by positivity)

theorem modeProfile_measurable (s : ℝ) : Measurable (modeProfile s) := by
  have H : Measurable (fun p:ℝ×ℝ=>p.2^(s-1)*exp (-p.2-p.1/p.2)) := by fun_prop
  have h := H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi (0:ℝ)))
  exact h.measurable.div_const _

/-- Schwinger positivity / contractivity at all positive masses and nonnegative b. -/
theorem modeProfile_mem_unit {a b : ℝ} (ha : 0<a) (hb : 0≤b) : modeProfile a b∈Icc (0:ℝ) 1 := by
  let f := fun u t : ℝ => t^(a-1)*exp (-t-u/t)
  have hzero : (∫t in Ioi 0,f 0 t)=Gamma a := by rw [Gamma_eq_integral ha];simp[f,mul_comm]
  have hzeroi := Integrable.of_integral_ne_zero (hzero ▸ (Gamma_pos_of_pos ha).ne')
  have hpos (u t:ℝ) (ht : 0<t) : 0≤f u t := mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le
  have hle (t:ℝ) (ht : 0<t) : f b t≤f 0 t := by
    unfold f;simp only [zero_div,sub_zero];exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self _ (div_nonneg hb ht.le))) (rpow_nonneg ht.le _)
  have hi : IntegrableOn (f b) (Ioi 0) := by
    apply hzeroi.mono' (show Measurable (f b) by unfold f;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [Real.norm_of_nonneg (hpos b t ht)];exact hle t ht
  change 0≤(∫t in Ioi 0,f b t)/Gamma a ∧ (∫t in Ioi 0,f b t)/Gamma a ≤ 1
  constructor
  · apply div_nonneg _ (Gamma_pos_of_pos ha).le;apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using hpos b t ht
  · rw [div_le_one (Gamma_pos_of_pos ha),←hzero];exact setIntegral_mono_on hi hzeroi measurableSet_Ioi hle

private def polySize (s : ℝ) (n : ℕ) : ℝ := ∑ k ∈ (counterPolynomial s n).support, |(counterPolynomial s n).coeff k|
private theorem polySize_nonneg (s : ℝ) (n : ℕ) : 0≤polySize s n := by unfold polySize;positivity

private theorem eval_bound {b : ℝ} (hb : 0≤b) (s : ℝ) (n : ℕ) :
    |(counterPolynomial s n).eval b|≤polySize s n*(max 1 b)^n := by
  let P:=counterPolynomial s n
  have hm : 1≤max 1 b := le_max_left _ _
  change |P.eval b|≤_
  rw [eval_eq_sum,sum_def,polySize,Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ P.support, |P.coeff k * b^k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum;intro k hk
      have hk' : k≤n := by by_contra! h;exact (mem_support_iff.mp hk) (counterPolynomial_coeff_above s n k h)
      rw [abs_mul,abs_of_nonneg (pow_nonneg hb _)]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hb (le_max_right 1 b) k).trans (pow_le_pow_right₀ hm hk')) (abs_nonneg _)

theorem counterPolynomial_evaluation_bound (s : ℝ) (n : ℕ) :
    ∃ C:ℝ, 0≤C ∧ ∀ b≥0, |(counterPolynomial s n).eval b|≤C*(max 1 b)^n :=
  ⟨polySize s n,polySize_nonneg s n,fun _ hb=>eval_bound hb s n⟩

theorem modeProfile_at_zero {a:ℝ}(ha:0<a) : modeProfile a 0=1 := by
  have H : (∫t:ℝ in Ioi 0,t^(a-1)*exp (-t-0/t))=Gamma a := by rw [Gamma_eq_integral ha];simp[mul_comm]
  rw [modeProfile,H,div_self (Gamma_pos_of_pos ha).ne']

def normalizedProfileRemainder (s : ℝ) (n : ℕ) (b : ℝ) :=
  (modeProfile (s+n) b-(counterPolynomial s n).eval b)/b^(s+n)

private theorem away_bound {s δ : ℝ} (hs : 0<s) (hδ : 0<δ) (n : ℕ) :
    ∃ M:ℝ, 0≤M ∧ ∀ b≥δ, |normalizedProfileRemainder s n b|≤M := by
  let a:=s+n;let B:=polySize s n
  have ha : 0<a := by dsimp[a];positivity
  have hB : 0≤B := polySize_nonneg s n
  let M:=1+B
  have hM : 0≤M := by dsimp[M];linarith
  refine ⟨max M (M/δ^a),le_trans hM (le_max_left ..),?_⟩
  intro b hbb;have hb := hδ.trans_le hbb
  have hU := modeProfile_mem_unit ha hb.le
  have hnum : |modeProfile a b-(counterPolynomial s n).eval b| ≤ 1+B*(max 1 b)^n :=
    (abs_sub _ _).trans (add_le_add ((abs_of_nonneg hU.1).le.trans hU.2) (eval_bound hb.le s n))
  unfold normalizedProfileRemainder;rw [abs_div,abs_of_pos (rpow_pos_of_pos hb _)]
  by_cases h : 1≤b
  · apply le_trans _ (le_max_left ..);rw [div_le_iff₀ (rpow_pos_of_pos hb _)]
    have hv : 1≤b^a := one_le_rpow h ha.le
    have hv' : b^n≤b^a := by rw [←rpow_natCast];apply rpow_le_rpow_of_exponent_le h;dsimp[a];linarith
    rw [max_eq_right h] at hnum
    have h' := mul_le_mul_of_nonneg_left hv' hB
    dsimp[M];nlinarith only [hnum,hv,h']
  · apply le_trans _ (le_max_right ..)
    rw [max_eq_left (le_of_not_ge h),one_pow,mul_one] at hnum
    exact div_le_div₀ hM hnum (rpow_pos_of_pos hδ a) (rpow_le_rpow hδ.le hbb ha.le)

private theorem near_bound {f:ℝ→ℝ}{L:ℝ}(h:Tendsto f (𝓝[>]0) (𝓝 L)) :
    ∃δ:ℝ, 0<δ ∧ ∀b∈Ioo 0 δ, |f b|≤|L|+1 := by
  have H := h.norm.eventually_lt_const (show ‖L‖<‖L‖+1 by linarith)
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp H
  exact ⟨δ,hδ,fun b hb=>(hd hb).le⟩

/-- Global in b, not just pointwise convergence: a single constant dominates
the normalized fractional field remainder at every radial depth and frequency. -/
theorem fractional_remainder_bounded {s : ℝ} (hs : 0<s) (hs' : s<1) (n : ℕ) :
    ∃M:ℝ, 0≤M ∧ ∀ b>0, |normalizedProfileRemainder s n b|≤M := by
  let L:=Gamma (-(s+n))/Gamma (s+n)
  obtain ⟨δ,hδ,hd⟩ := near_bound (profile_counterterm_tower hs hs' n)
  obtain ⟨B,hB,hbig⟩ := away_bound hs hδ n
  exact ⟨max (|L|+1) B,le_trans hB (le_max_right ..),fun b hb=>by
    by_cases h:b<δ
    · exact (hd b ⟨hb,h⟩).trans (le_max_left ..)
    · exact (hbig b (le_of_not_gt h)).trans (le_max_right ..)⟩

/-- Endpoint version: logarithmic high-frequency growth is the only loss
after physically subtracting the integer-order local anomaly. -/
theorem integer_remainder_bounded (n : ℕ) :
    ∃M:ℝ, 0≤M ∧ ∀ b>0, |normalizedProfileRemainder 1 n b-logCoefficient n*log b|≤M+|logCoefficient n| * max 0 (log b) := by
  let c:=logCoefficient n;let L:=c*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ))
  have H : Tendsto (fun b:ℝ=>normalizedProfileRemainder 1 n b-c*log b) (𝓝[>] 0) (𝓝 L) := by
    apply (integer_profile_finite_part n).congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    unfold normalizedProfileRemainder;dsimp[c];field_simp [(rpow_pos_of_pos (show 0<b from hb) (1+(n:ℝ))).ne']
  obtain ⟨δ,hδ,hd⟩ := near_bound H
  obtain ⟨B,hB,hbig⟩ := away_bound zero_lt_one hδ n
  let M:=max (|L|+1) (B+|c| *|log δ|)
  have hM:0≤M := le_trans (by positivity) (le_max_left ..)
  refine ⟨M,hM,fun b hb=>?_⟩
  by_cases h:b<δ
  · apply (hd b ⟨hb,h⟩).trans;apply le_trans (le_max_left ..);exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (le_max_left ..))
  · have hlog := log_le_log hδ (le_of_not_gt h)
    have her : |log b| ≤ |log δ|+max 0 (log b) := by
      rw [abs_le];constructor
      · linarith [neg_abs_le (log δ),le_max_left 0 (log b)]
      · linarith [abs_nonneg (log δ),le_max_right 0 (log b)]
    apply (abs_sub _ _).trans;rw [abs_mul]
    have h' := mul_le_mul_of_nonneg_left her (abs_nonneg c)
    have h'' := hbig b (le_of_not_gt h)
    have hm : B+|c| *|log δ|≤M := le_max_right .. 
    change _ + |c| *|log b|≤M+|c| *max 0 (log b)
    linarith

#print axioms integer_remainder_bounded
end
end AdS4CFT3.Scalar
