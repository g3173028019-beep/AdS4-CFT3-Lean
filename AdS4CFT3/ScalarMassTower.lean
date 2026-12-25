import AdS4CFT3.ScalarFiniteMode
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Noninteger scalar masses: the nonlocal coefficient after recursively
subtracting a genuine polynomial in b = |k|² z²/4, at finite radial cutoff. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT CFT.Riesz Real MeasureTheory Set Filter Polynomial
open scoped RealInnerProductSpace Topology
noncomputable section

private def Wt (s b t : ℝ) := t^(s-1)*exp (-t-b/t)
private theorem wt_zero {s : ℝ} (hs : 0<s) : (∫ t in Ioi 0,Wt s 0 t)=Gamma s := by
  rw [Gamma_eq_integral hs]; simp [Wt,mul_comm]

private theorem wt_integrable {s b : ℝ} (hs : 0<s) (hb : 0≤b) : IntegrableOn (Wt s b) (Ioi 0) := by
  have h0 : IntegrableOn (Wt s 0) (Ioi 0) := Integrable.of_integral_ne_zero ((wt_zero hs) ▸ (Gamma_pos_of_pos hs).ne')
  apply h0.mono' (show Measurable (Wt s b) by unfold Wt;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  unfold Wt; rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)]
  simp only [zero_div,sub_zero]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _ (div_nonneg hb (le_of_lt ht)))) (rpow_nonneg (le_of_lt ht) _)

/-- Continuous source normalization of all regular spectral profiles. -/
theorem modeProfile_boundary {s : ℝ} (hs : 0<s) : Tendsto (modeProfile s) (𝓝[>] 0) (𝓝 1) := by
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (l:=𝓝[>] (0:ℝ)) (F:=Wt s) (f:=Wt s 0) (Wt s 0)
    (Eventually.of_forall (fun b => (show Measurable (Wt s b) by unfold Wt;fun_prop).aestronglyMeasurable)) (by
      filter_upwards [self_mem_nhdsWithin] with b hb
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      unfold Wt; rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)]
      simp only [zero_div,sub_zero]; exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (sub_le_self _ (div_nonneg (le_of_lt hb) (le_of_lt ht)))) (rpow_nonneg (le_of_lt ht) _))
    (wt_integrable hs le_rfl) (Eventually.of_forall (fun t =>
      (show Continuous (fun b => Wt s b t) by unfold Wt; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have H' := H.div_const (Gamma s)
  rw [wt_zero hs,div_self (Gamma_pos_of_pos hs).ne'] at H'
  exact H'

/-- Exact lowering recurrence, obtained by differentiating the finite-depth
integral with a proved Γ(s)-integrable majorant. -/
theorem modeProfile_succ_derivative {s b : ℝ} (hs : 0<s) (hb : 0<b) :
    HasDerivAt (modeProfile (s+1)) (-modeProfile s b/s) b := by
  have hdiff (t u : ℝ) (ht : 0<t) : HasDerivAt (fun r => Wt (s+1) r t) (-Wt s u t) u := by
    apply ((((hasDerivAt_const u (-t)).sub ((hasDerivAt_id u).div_const t)).exp).const_mul (t^(s+1-1))).congr_deriv
    unfold Wt; rw [Real.rpow_sub ht s 1,rpow_one]; simp;ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=Wt (s+1)) (F':=fun u t => -Wt s u t) (bound:=Wt s 0) (Ioi_mem_nhds hb)
    (Eventually.of_forall (fun u => (show Measurable (Wt (s+1) u) by unfold Wt;fun_prop).aestronglyMeasurable))
    (wt_integrable (by linarith) hb.le)
    (show Measurable (fun t => -Wt s b t) by unfold Wt;fun_prop).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      intro u hu; unfold Wt; rw [norm_neg,Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le)]
      simp only [zero_div,sub_zero]; exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (sub_le_self _ (div_nonneg (le_of_lt hu) (le_of_lt ht)))) (rpow_nonneg (le_of_lt ht) _))
    (wt_integrable hs le_rfl) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact fun u _ => hdiff t u ht)).2
  apply (H.div_const (Gamma (s+1))).congr_deriv
  rw [integral_neg,Gamma_add_one hs.ne']; change _= -( (∫ t in Ioi 0,Wt s b t)/Gamma s)/s;ring

private theorem base_coefficient {s : ℝ} (hs : 0<s) (hs' : s<1) :
    Tendsto (fun b : ℝ => (modeProfile s b-1)/b^s) (𝓝[>] 0) (𝓝 (Gamma (-s)/Gamma s)) := by
  obtain ⟨ξ,hξ⟩ := exists_norm_eq E3 (inv_nonneg.mpr pi_pos.le)
  have hw : physicalFrequencySq ξ=1 := by unfold physicalFrequencySq;rw [hξ];field_simp [pi_pos.ne']
  let d := 3/2+s
  have hd : 3/2<d := by dsimp[d];linarith
  have hc : ContDiff ℝ 2 (cosineSource ξ) := by unfold cosineSource; exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have cb (y : E3) : |cosineSource ξ y|≤1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  have H := fractional_response_C2 hd (show d<5/2 by dsimp[d];linarith) 0 hc cb
  have hI : (1/(2*kernelMass d))*(∫ v : E3,fractionalDensity d 0 (cosineSource ξ) 0 v)=spectralResponse s ξ := by
    have hh := normalized_cosine_moment hs hs' ξ
    have he (v : E3) : fractionalDensity d 0 (cosineSource ξ) 0 v= (-2)*(power d v*(1-cosineSource ξ v)) := by
      rw [fractionalDensity,cosine_symmetric,show cosineSource ξ 0=1 by simp[cosineSource]]; unfold power
      simp only [zero_pow (by decide : 2≠0),add_zero];rw [←rpow_natCast ‖v‖ 2,←rpow_mul (norm_nonneg _)];push_cast
      rw [show (2:ℝ)*(-d)=-(2*d) by ring];ring
    change (∫ v : E3,power d v*(1-cosineSource ξ v))/kernelMass d = -spectralResponse s ξ at hh
    simp_rw [he];rw [integral_const_mul];linear_combination -hh
  rw [hI,show cosineSource ξ 0=1 by simp[cosineSource],show 2*d-3=2*s by dsimp[d];ring] at H
  have hgamma : spectralResponse s ξ=Gamma (-s)/Gamma s := by
    unfold spectralResponse; change -(Gamma (1-s)/(s*Gamma s))*(physicalFrequencySq ξ)^s=_
    rw [hw,one_rpow,mul_one,show 1-s= -s+1 by ring,Gamma_add_one (neg_ne_zero.mpr hs.ne')];field_simp [hs.ne']
  rw [hgamma] at H
  have hsqrt : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sqrt_zero] using continuous_sqrt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with b hb using (sqrt_pos.mpr (show 0<b from hb))
  apply (H.comp hsqrt).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hp : 0<b := hb
  change (sqrt b ^ (d-3)*sourcedField d (cosineSource ξ) 0 (sqrt b)-1)/sqrt b ^ (2*s) = _
  rw [finite_mode_profile hs (sqrt_pos.mpr hp),hw,one_mul,sq_sqrt hp.le,Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,show (1/2:ℝ)*(2*s)=s by ring]

/-- Coefficientwise antiderivative of a real polynomial with zero constant. -/
def counterPrimitive (p : ℝ[X]) : ℝ[X] := p.sum fun n c => monomial (n+1) (c/(n+1:ℕ))

private theorem derivative_primitive (p : ℝ[X]) : derivative (counterPrimitive p)=p := by
  rw [counterPrimitive,sum_def,derivative_sum]
  simp only [derivative_monomial_succ,Nat.cast_add,Nat.cast_one]
  calc
    _ = ∑ k ∈ p.support, monomial k (p.coeff k) := by
      apply Finset.sum_congr rfl; intro k hk; rw [div_mul_cancel₀ _ (by positivity : (k:ℝ)+1≠0)]
    _ = p := p.sum_monomial_eq

private theorem eval_zero_primitive (p : ℝ[X]) : (counterPrimitive p).eval 0=0 := by
  rw [counterPrimitive,eval_sum];simp [Polynomial.sum_def]

/-- The UV local counterterms are actual polynomials, built without any
analytic-continuation premise: P₀=1 and P'_{n+1}=−P_n/(s+n), P_{n+1}(0)=1. -/
def counterPolynomial (s : ℝ) : ℕ→ℝ[X]
  | 0 => 1
  | n+1 => 1-C ((s+n)⁻¹)*counterPrimitive (counterPolynomial s n)

@[simp] theorem counterPolynomial_zero (s : ℝ) (n : ℕ) : (counterPolynomial s n).eval 0=1 := by
  cases n <;> simp [counterPolynomial,eval_zero_primitive]

theorem counterPolynomial_derivative (s : ℝ) (n : ℕ) :
    derivative (counterPolynomial s (n+1))= -C ((s+n)⁻¹)*counterPolynomial s n := by
  simp [counterPolynomial,derivative_primitive]

/-- Noninteger mass tower. For 0<s<1 and every n, after subtracting the
counterterm polynomial up to order n, the actual positive-depth Schwinger
profile divided by b^(s+n) has the finite coefficient Γ(−s−n)/Γ(s+n).
The induction uses the differentiated integral and one-sided l'Hôpital. -/
theorem profile_counterterm_tower {s : ℝ} (hs : 0<s) (hs' : s<1) (n : ℕ) :
    Tendsto (fun b : ℝ => (modeProfile (s+n) b-(counterPolynomial s n).eval b)/b^(s+n))
      (𝓝[>] 0) (𝓝 (Gamma (-(s+n))/Gamma (s+n))) := by
  induction n with
  | zero => simpa [counterPolynomial] using base_coefficient hs hs'
  | succ n ih =>
    let a := s+n
    have ha : 0<a := by dsimp [a]; positivity
    have ha1 : 0<a+1 := by linarith
    have hcoe : s+(n+1:ℕ)=a+1 := by dsimp [a]; push_cast; ring
    rw [hcoe]
    let F := fun b : ℝ => modeProfile (a+1) b-(counterPolynomial s (n+1)).eval b
    let F' := fun b : ℝ => -(modeProfile a b-(counterPolynomial s n).eval b)/a
    have hF (b : ℝ) (hb : 0<b) : HasDerivAt F (F' b) b := by
      apply ((modeProfile_succ_derivative ha hb).sub ((counterPolynomial s (n+1)).hasDerivAt b)).congr_deriv
      rw [counterPolynomial_derivative,eval_mul,eval_neg,eval_C]; dsimp [F',a]; ring
    have hG (b : ℝ) (hb : 0<b) : HasDerivAt (fun b:ℝ => b^(a+1)) ((a+1)*b^a) b := by
      apply (Real.hasDerivAt_rpow_const (p:=a+1) (Or.inl hb.ne')).congr_deriv
      rw [add_sub_cancel_right]
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have H := (modeProfile_boundary ha1).sub (((counterPolynomial s (n+1)).hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [counterPolynomial_zero,sub_self] at H; exact H
    have hG0 : Tendsto (fun b:ℝ => b^(a+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow ha1.ne'] using (Real.continuousAt_rpow_const 0 (a+1) (.inr ha1.le)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have hΓ : (Gamma (-a)/Gamma a)/(-(a*(a+1)))=Gamma (-(a+1))/Gamma (a+1) := by
      rw [Gamma_add_one ha.ne',show -a= -(a+1)+1 by ring,Gamma_add_one (neg_ne_zero.mpr ha1.ne')];field_simp [ha.ne',ha1.ne',(Gamma_pos_of_pos ha).ne']
    have hrat : Tendsto (fun b : ℝ => F' b/((a+1)*b^a)) (𝓝[>] 0) (𝓝 (Gamma (-(a+1))/Gamma (a+1))) := by
      rw [←hΓ]
      apply (ih.div_const (-(a*(a+1)))).congr'
      filter_upwards [self_mem_nhdsWithin] with b hb
      change ((modeProfile a b-(counterPolynomial s n).eval b)/b^a)/(-(a*(a+1)))=(-(modeProfile a b-(counterPolynomial s n).eval b)/a)/((a+1)*b^a)
      field_simp [ha.ne',ha1.ne',(rpow_pos_of_pos (show 0<b from hb) a).ne']
    have hu : ∀ᶠ b : ℝ in 𝓝[>] 0, 0<b := self_mem_nhdsWithin
    exact HasDerivAt.lhopital_zero_nhdsGT (hu.mono (fun b hb => hF b hb))
      (hu.mono (fun b hb => hG b hb))
      (hu.mono (fun b hb => mul_ne_zero ha1.ne' (rpow_pos_of_pos hb a).ne')) hF0 hG0 hrat

/-- The same theorem on the actual bulk convolution, not an abstract Bessel
series: b=w z² and each polynomial term is local in momentum (w=|k|²/4). -/
theorem finite_field_counterterm_tower {s : ℝ} (hs : 0<s) (hs' : s<1) (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (fun z : ℝ => (z^(3/2+(s+n)-3)*sourcedField (3/2+(s+n)) (cosineSource ξ) 0 z
      -(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2))/z^(2*(s+n))) (𝓝[>] 0)
      (𝓝 ((Gamma (-(s+n))/Gamma (s+n))*(physicalFrequencySq ξ)^(s+n))) := by
  let a := s+n; let w := physicalFrequencySq ξ
  have ha : 0<a := by dsimp[a];positivity
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have harg : Tendsto (fun z : ℝ => w*z^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · have H : Continuous (fun z:ℝ => w*z^2) := by fun_prop
      simpa using H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hw (sq_pos_of_pos (show 0<z from hz))
  apply (((profile_counterterm_tower hs hs' n).comp harg).mul_const (w^a)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0<z := hz
  change ((modeProfile a (w*z^2)-(counterPolynomial s n).eval (w*z^2))/(w*z^2)^a)*w^a = _
  rw [finite_mode_profile ha hp,Real.mul_rpow hw.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hp.le]; push_cast
  field_simp [(rpow_pos_of_pos hw a).ne']
  rw [mul_comm (z^2) (physicalFrequencySq ξ)]; exact mul_comm _ _

#print axioms finite_field_counterterm_tower
end
end AdS4CFT3.Scalar
