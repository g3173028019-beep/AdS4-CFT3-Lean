import AdS4CFT3.TwistedLogBranch
/-! # The physical radial imaginary dilogarithm and its inverted branch
Define the continued value by integrating the actual principal logarithm.
On the unit disk this agrees with the absolutely convergent dilogarithm
power series; outside, the reflection polynomial is a theorem. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Complex MeasureTheory
open scoped Topology
def liTerm (θ T:ℝ)(n:ℕ):ℝ:=Real.sin (n*θ)/(n:ℝ)^2*Real.exp (n*T)
def small (θ T:ℝ):ℝ:=∑'n:ℕ,liTerm θ T n
def radial (θ T:ℝ):ℝ:=small θ 0+∫s in (0:ℝ)..T,logSlope θ s
private theorem exponential (θ:ℝ):phase θ=Complex.exp ((θ:ℂ)*I):=by
  unfold phase;rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]
private theorem exp_phase (θ s:ℝ):((Real.exp s:ℂ)*phase θ)=Complex.exp ((s:ℂ)+(θ:ℂ)*I):=by
  rw [Complex.ofReal_exp,exponential,Complex.exp_add]
private theorem mode_im (θ s:ℝ)(n:ℕ):
    (((Real.exp s:ℂ)*phase θ)^n/(n:ℂ)).im=Real.sin (n*θ)/(n:ℝ)*Real.exp (n*s):=by
  rw [exp_phase,←Complex.exp_nat_mul]
  have hh:(n:ℂ)*((s:ℂ)+(θ:ℂ)*I)=↑((n:ℝ)*s)+↑((n:ℝ)*θ)*I:=by push_cast;ring
  rw [hh,←exp_phase]
  rw [Complex.div_natCast_im];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,phase_im];ring
theorem log_series {θ s:ℝ}(hs:s<0):
    HasSum (fun n:ℕ=>Real.sin (n*θ)/(n:ℝ)*Real.exp (n*s)) (logSlope θ s):=by
  have hnorm:‖(Real.exp s:ℂ)*phase θ‖<1:=by
    rw [exp_phase,Complex.norm_exp];simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact Real.exp_lt_one_iff.mpr hs
  have hz:=Complex.hasSum_im (Complex.hasSum_taylorSeries_neg_log hnorm)
  simp_rw [mode_im] at hz
  simpa only [Complex.neg_im,Complex.log_im,logSlope,node] using hz
private def diffMode (v:ℝ)(n:ℕ)(s:ℝ):ℝ:=v/(n:ℝ)*Real.exp (n*s)
private theorem eval {T:ℝ}(hT:T≤0)(v:ℝ)(n:ℕ):
    (∫s:ℝ in Set.Ico T 0,diffMode v n s)=v/(n:ℝ)^2*(1-Real.exp (n*T)):=by
  by_cases hn:n=0
  · simp [hn,diffMode]
  · have hr:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le hT]
    unfold diffMode;rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hr.ne',integral_exp]
    simp only [mul_zero,Real.exp_zero,smul_eq_mul];ring
private theorem modesInt {T:ℝ}(hT:T≤0)(v:ℝ)(n:ℕ):IntegrableOn (diffMode v n) (Set.Ico T 0):=by
  exact (show Continuous (diffMode v n) by unfold diffMode;fun_prop).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
private theorem normInt {T:ℝ}(hT:T≤0)(θ:ℝ)(n:ℕ):
    (∫s:ℝ in Set.Ico T 0,‖diffMode (Real.sin (n*θ)) n s‖)≤1/(n:ℝ)^2:=by
  have hnorm (s:ℝ):‖diffMode (Real.sin (n*θ)) n s‖=diffMode |Real.sin (n*θ)| n s:=by
    unfold diffMode;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ))]
  simp_rw [hnorm];rw [eval hT]
  have hne:0≤1-Real.exp (n*T):=by rw [sub_nonneg,Real.exp_le_one_iff];exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hT
  calc
    _≤(1/(n:ℝ)^2)*1:=by apply mul_le_mul _ _ hne (by positivity);gcongr;exact Real.abs_sin_le_one _;linarith [Real.exp_pos ((n:ℝ)*T)]
    _= _:=mul_one _
private theorem small_sum (θ:ℝ){T:ℝ}(hT:T≤0):Summable (liTerm θ T):=by
  apply (Real.summable_one_div_nat_pow.mpr (by decide:1<2)).of_norm_bounded
  intro n;unfold liTerm;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_nonneg (sq_nonneg (n:ℝ))]
  calc
    _≤(1/(n:ℝ)^2)*1:=by
      apply mul_le_mul _ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hT)) (Real.exp_pos _).le (by positivity)
      gcongr;exact Real.abs_sin_le_one _
    _= _:=mul_one _
theorem inside {θ T:ℝ}(hT:T≤0):radial θ T=small θ T:=by
  have hsum:=Real.summable_one_div_nat_pow.mpr (by decide:1<2)
  have E : (∫s:ℝ in Set.Ico T 0,logSlope θ s)=
      (∑'n:ℕ,liTerm θ 0 n)-(∑'n:ℕ,liTerm θ T n):=by
    trans ∫s:ℝ in Set.Ico T 0,∑'n:ℕ,diffMode (Real.sin (n*θ)) n s
    · apply setIntegral_congr_fun measurableSet_Ico;intro s hs;exact (log_series (θ:=θ) hs.2).tsum_eq.symm
    · rw [←integral_tsum_of_summable_integral_norm (fun n=>modesInt hT _ n)
        (Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) (normInt hT θ) hsum),
        ←(small_sum θ le_rfl).tsum_sub (small_sum θ hT)]
      apply tsum_congr;intro n;rw [eval hT];unfold liTerm;simp;ring
  unfold radial small;rw [intervalIntegral.integral_symm T 0,intervalIntegral.integral_of_le hT,←integral_Ico_eq_integral_Ioc,E];ring
theorem continued_branch {θ:ℝ}(h0:0<θ)(hπ:θ<2*Real.pi){T:ℝ}(ht:0≤T):
    radial θ T=small θ (-T)+(Real.pi-θ)*T:=by
  have hc:=continuous_logSlope h0 hπ
  have hinv:(∫s in (0:ℝ)..T,logSlope θ (-s))= -(∫s in (0:ℝ)..(-T),logSlope θ s):=by
    rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_symm]
  have hc':Continuous (fun s:ℝ=>logSlope θ (-s)):=hc.comp continuous_neg
  have E:(∫s in (0:ℝ)..T,logSlope θ s)-(∫s in (0:ℝ)..(-T),logSlope θ s)=(Real.pi-θ)*T:=by
    rw [sub_eq_add_neg,←hinv,←intervalIntegral.integral_add (hc.intervalIntegrable ..)
      (hc'.intervalIntegrable ..)]
    simp_rw [log_slope_reflection h0 hπ];simp;ring
  rw [←inside (θ:=θ) (neg_nonpos.mpr ht)]
  unfold radial;linarith
#print axioms inside
#print axioms continued_branch
end AdS4CFT3.Twisted.RadialBethe

