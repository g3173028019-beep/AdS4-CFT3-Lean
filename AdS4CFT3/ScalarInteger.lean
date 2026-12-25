import AdS4CFT3.ScalarTowerResponse
import AdS4CFT3.ScalarRawLog

/-! Every positive integer order has a logarithmic, rather than fractional
power, normalizable part. Its factorial residue is computed by an induction
on exact bulk profiles at positive regulator; not an analytic continuation. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section

def logCoefficient (n : ℕ) : ℝ := (-1:ℝ)^n/((n.factorial:ℝ)*((n+1).factorial:ℝ))

theorem logCoefficient_step (n : ℕ) :
    logCoefficient (n+1)= -logCoefficient n/(((n:ℝ)+1)*(n+2)) := by
  unfold logCoefficient
  rw [Nat.factorial_succ (n+1),Nat.factorial_succ n,pow_succ];push_cast
  field_simp;ring

private theorem log_denominator {a : ℝ} (ha : 0<a) :
    (∀ᶠ b : ℝ in 𝓝[>] 0, a*log b+1 ≠ 0) ∧
    Tendsto (fun b : ℝ => log b/(a*log b+1)) (𝓝[>] 0) (𝓝 a⁻¹) := by
  have hne : ∀ᶠ b : ℝ in 𝓝[>] 0, a*log b+1≠0 := by
    filter_upwards [tendsto_log_nhdsGT_zero.eventually_lt_atBot (-1/a)] with b hb
    apply ne_of_lt; have H := (lt_div_iff₀ ha).mp hb;linarith
  refine ⟨hne,?_⟩
  have hi := tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have H : Tendsto (fun b:ℝ => (a+(log b)⁻¹)⁻¹) (𝓝[>] 0) (𝓝 a⁻¹) := by
    simpa only [add_zero,Function.comp_apply] using (hi.const_add a).inv₀ (by simpa using ha.ne')
  apply H.congr'
  filter_upwards [hne,tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with b hb hl
  rw [inv_eq_one_div]; field_simp [(ne_of_lt hl),hb]

private theorem base_log : Tendsto (fun b : ℝ => (modeProfile 1 b-1)/(b*log b)) (𝓝[>] 0) (𝓝 1) := by
  have hu : ∀ᶠ b:ℝ in 𝓝[>] 0, 0<b := self_mem_nhdsWithin
  have hF (b : ℝ) (hb : 0<b) : HasDerivAt (fun b => modeProfile 1 b-1) (deriv (modeProfile 1) b) b :=
    (resonant_profile_differentiable hb).hasDerivAt.sub_const 1
  have hG (b : ℝ) (hb : 0<b) : HasDerivAt (fun b : ℝ => b*log b) (1*log b+1) b := by
    apply ((hasDerivAt_id b).mul (hasDerivAt_log hb.ne')).congr_deriv;simp [hb.ne']
  have hF0 : Tendsto (fun b => modeProfile 1 b-1) (𝓝[>] 0) (𝓝 0) := by simpa using (modeProfile_boundary zero_lt_one).sub_const 1
  have hG0 : Tendsto (fun b : ℝ => b*log b) (𝓝[>] 0) (𝓝 0) := by simpa only [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  obtain ⟨hne,hrat⟩ := log_denominator (show (0:ℝ)<1 by norm_num)
  have hd : Tendsto (fun b : ℝ => deriv (modeProfile 1) b/(1*log b+1)) (𝓝[>] 0) (𝓝 1) := by
    have H := resonant_profile_deriv_ratio.mul hrat
    simp only [inv_one,mul_one] at H
    apply H.congr'
    filter_upwards [tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with b hb
    rw [div_mul_div_comm,mul_comm (deriv (modeProfile 1) b),mul_div_mul_left _ _ (ne_of_lt hb)]
  exact HasDerivAt.lhopital_zero_nhdsGT (hu.mono (fun b hb => hF b hb)) (hu.mono (fun b hb => hG b hb)) hne hF0 hG0 hd

/-- For integer order m=n+1 the first nonlocal term is
(−1)^n b^(n+1) log b/[n!(n+1)!], after P_n is subtracted. -/
theorem integer_profile_tower (n : ℕ) :
    Tendsto (fun b : ℝ => (modeProfile (1+n) b-(counterPolynomial 1 n).eval b)/(b^(1+(n:ℝ))*log b))
      (𝓝[>] 0) (𝓝 (logCoefficient n)) := by
  induction n with
  | zero => simpa [counterPolynomial,logCoefficient] using base_log
  | succ n ih =>
    let a := 1+(n:ℝ)
    have ha : 0<a := by dsimp[a];positivity
    have ha1 : 0<a+1 := by linarith
    have hcast : 1+((n+1:ℕ):ℝ)=a+1 := by dsimp[a];push_cast;ring
    rw [hcast]
    let F := fun b : ℝ => modeProfile (a+1) b-(counterPolynomial 1 (n+1)).eval b
    let F' := fun b : ℝ => -(modeProfile a b-(counterPolynomial 1 n).eval b)/a
    have hF (b : ℝ) (hb : 0<b) : HasDerivAt F (F' b) b := by
      apply ((modeProfile_succ_derivative ha hb).sub ((counterPolynomial 1 (n+1)).hasDerivAt b)).congr_deriv
      rw [counterPolynomial_derivative,eval_mul,eval_neg,eval_C];dsimp [F',a];ring
    have hG (b : ℝ) (hb : 0<b) : HasDerivAt (fun b:ℝ => b^(a+1)*log b) (b^a*((a+1)*log b+1)) b := by
      apply ((Real.hasDerivAt_rpow_const (p:=a+1) (Or.inl hb.ne')).mul (hasDerivAt_log hb.ne')).congr_deriv
      rw [add_sub_cancel_right,rpow_add_one hb.ne',mul_assoc]; field_simp [hb.ne']
    have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have H := (modeProfile_boundary ha1).sub (((counterPolynomial 1 (n+1)).hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [counterPolynomial_zero,sub_self] at H;exact H
    have hG0 : Tendsto (fun b:ℝ => b^(a+1)*log b) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero ha1
    obtain ⟨hden,hrat⟩ := log_denominator ha1
    have H := ((ih.const_mul (-(a⁻¹))).mul hrat)
    have hc : -(a⁻¹)*logCoefficient n*(a+1)⁻¹=logCoefficient (n+1) := by
      rw [logCoefficient_step]; dsimp[a]; simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [hc] at H
    have hfrac : Tendsto (fun b : ℝ => F' b/(b^a*((a+1)*log b+1))) (𝓝[>] 0) (𝓝 (logCoefficient (n+1))) := by
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin,hden,tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with b hb hd hl
      change (-(a⁻¹)*((modeProfile a b-(counterPolynomial 1 n).eval b)/(b^a*log b)))*(log b/((a+1)*log b+1)) = _
      unfold F';field_simp [ha.ne',ne_of_lt hl,hd,(rpow_pos_of_pos (show 0<b from hb) a).ne']
    have hu : ∀ᶠ b:ℝ in 𝓝[>] 0, 0<b := self_mem_nhdsWithin
    exact HasDerivAt.lhopital_zero_nhdsGT (hu.mono (fun b hb => hF b hb)) (hu.mono (fun b hb => hG b hb))
      (hu.and hden |>.mono (fun b h => mul_ne_zero (rpow_pos_of_pos h.1 a).ne' h.2)) hF0 hG0 hfrac

/-- The dimensionless Fourier boundary variable b=wz² approaches zero from above. -/
theorem frequency_cutoff_tendsto {w : ℝ} (hw : 0<w) :
    Tendsto (fun z : ℝ => w*z^2) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H : Continuous (fun z:ℝ => w*z^2) := by fun_prop
    simpa using H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hw (sq_pos_of_pos (show 0<z from hz))

private theorem log_frequency_scale {w : ℝ} (hw : 0<w) :
    Tendsto (fun z:ℝ => log (w*z^2)/log z) (𝓝[>] 0) (𝓝 2) := by
  have hi := (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero).const_mul (log w)
  have H := hi.const_add 2
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with z hz hlog
  rw [log_mul hw.ne' (pow_ne_zero 2 (show 0<z from hz).ne'),log_pow];push_cast
  change 2+log w*(log z)⁻¹=_
  field_simp [ne_of_lt hlog];ring

/-- All actual regulated source fields at each integer order: after local
polynomial subtraction the coefficient of z^(2m) log z is 2 c_(m−1) w^m. -/
theorem field_integer_mass_tower (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (fun z : ℝ => (z^(3/2+(1+(n:ℝ))-3)*sourcedField (3/2+(1+n)) (cosineSource ξ) 0 z -
       (counterPolynomial 1 n).eval (physicalFrequencySq ξ*z^2))/(z^(2*(1+(n:ℝ)))*log z))
      (𝓝[>] 0) (𝓝 (2*logCoefficient n*(physicalFrequencySq ξ)^(1+(n:ℝ)))) := by
  let a := 1+(n:ℝ); let w:=physicalFrequencySq ξ
  have ha : 0<a := by dsimp[a];positivity
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have harg := frequency_cutoff_tendsto hw
  have H := (((integer_profile_tower n).comp harg).mul (log_frequency_scale hw)).const_mul (w^a)
  have hc : w^a*(logCoefficient n*2)=2*logCoefficient n*w^a := by ring
  rw [←hc];apply H.congr'
  filter_upwards [self_mem_nhdsWithin,(tendsto_log_nhdsGT_zero.comp harg).eventually_lt_atBot 0] with z hz hlog
  have hp : 0<z := hz
  rw [finite_mode_profile ha hp ξ]
  change w^a*((modeProfile a (w*z^2)-(counterPolynomial 1 n).eval (w*z^2))/((w*z^2)^a*log (w*z^2))*(log (w*z^2)/log z))=_
  change _=(modeProfile a (w*z^2)-(counterPolynomial 1 n).eval (w*z^2))/(z^(2*a)*log z)
  have hpow : (w*z^2)^a=w^a*z^(2*a) := by
    rw [Real.mul_rpow hw.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hp.le];norm_num
  have hne : log (w*z^2)≠0 := ne_of_lt hlog
  rw [hpow]; field_simp [(rpow_pos_of_pos hw a).ne',(rpow_pos_of_pos hp (2*a)).ne',hne]

/-- Canonical radial logarithmic anomaly for each positive integer order
m=n+1: exactly 4m c_(m−1) (|k|²/4)^m. The normal derivative is taken before the limit. -/
theorem canonical_integer_mass_tower (n : ℕ) {ξ : E3} (hξ : ξ≠0) :
    Tendsto (fun z:ℝ => renormalizedModeMomentum 1 n ξ z/log z) (𝓝[>] 0)
      (𝓝 (4*(1+(n:ℝ))*logCoefficient n*(physicalFrequencySq ξ)^(1+(n:ℝ)))) := by
  cases n with
  | zero =>
    norm_num [logCoefficient]
    have he (z : ℝ) (hz : 0<z) : subtractedRadialResponse (5/2) (localCounterField 1 0 ξ) z=0 := by
      have hct : localCounterField 1 0 ξ=fun t:ℝ => t^(3-(5/2:ℝ)) := by funext t; norm_num [localCounterField,counterPolynomial]
      rw [hct,subtractedRadialResponse,(hasDerivAt_rpow_const (p:=3-(5/2:ℝ)) (Or.inl hz.ne')).deriv,rpow_sub hz (3-5/2) 1,rpow_one]
      field_simp [hz.ne'];ring
    apply (resonant_raw_logarithm hξ).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold renormalizedModeMomentum
    norm_num only [Nat.cast_zero,add_zero,show 3/(2:ℝ)+1=5/2 by norm_num]
    rw [he z hz,sub_zero]
  | succ n =>
    let a:=1+(n:ℝ); let w:=physicalFrequencySq ξ
    have ha : 0<a := by dsimp[a];positivity
    have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    have hcast : 1+((n+1:ℕ):ℝ)=a+1 := by dsimp[a];push_cast;ring
    have harg := frequency_cutoff_tendsto hw
    have H := (((integer_profile_tower n).comp harg).mul (log_frequency_scale hw)).const_mul (-2*w^(a+1)/a)
    have hc : (-2*w^(a+1)/a)*(logCoefficient n*2)=4*(a+1)*logCoefficient (n+1)*w^(a+1) := by
      rw [logCoefficient_step];have h : (n:ℝ)+1=a := by dsimp[a];ring
      have h' : (n:ℝ)+2=a+1 := by dsimp[a];ring
      rw [h,h'];field_simp[ha.ne',(show 0<a+1 by linarith).ne'];ring
    rw [hcast,←hc];apply H.congr'
    filter_upwards [self_mem_nhdsWithin,(tendsto_log_nhdsGT_zero.comp harg).eventually_lt_atBot 0] with z hz hlog
    rw [raised_momentum_identity zero_lt_one hz n hξ]
    change (-2*w^(a+1)/a)*((modeProfile a (w*z^2)-(counterPolynomial 1 n).eval (w*z^2))/((w*z^2)^a*log (w*z^2))*(log (w*z^2)/log z))=_
    change _ = ((-2*w^(a+1)/a)*((modeProfile a (w*z^2)-(counterPolynomial 1 n).eval (w*z^2))/(w*z^2)^a))/log z
    have hne : log (w*z^2)≠0 := ne_of_lt hlog
    field_simp [hne]

#print axioms canonical_integer_mass_tower
end
end AdS4CFT3.Scalar
