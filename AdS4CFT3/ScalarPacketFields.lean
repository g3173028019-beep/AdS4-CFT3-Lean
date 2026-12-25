import AdS4CFT3.ScalarCounterterms
import AdS4CFT3.ScalarPacketBridge

/-! Fourier packets with no compact-frequency-support premise. These results
control actual finite-depth extension fields under the absolute moment appropriate
to the fractional or resonant integer order. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter Polynomial
open scoped Topology RealInnerProductSpace
noncomputable section

@[fun_prop] theorem physicalFrequencySq_measurable : Measurable physicalFrequencySq := by unfold physicalFrequencySq;fun_prop
theorem frequency_nonneg (ξ:E3) : 0≤physicalFrequencySq ξ := by unfold physicalFrequencySq;positivity
theorem frequency_pos {ξ:E3} (hξ:ξ≠0) : 0<physicalFrequencySq ξ := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))

def spectralAmplitude (g θ:E3→ℝ) (x ξ:E3) := g ξ*phasedCos θ x ξ
def HasSpectralMoment (g:E3→ℝ) (a:ℝ) := Integrable (fun ξ:E3=> |g ξ| * (physicalFrequencySq ξ)^a)
def HasLogSpectralMoment (g:E3→ℝ) (a:ℝ) := Integrable (fun ξ:E3=> (|g ξ| * (physicalFrequencySq ξ)^a)*(1+|log (physicalFrequencySq ξ)|))
def packetLocalPolynomial (s:ℝ)(n:ℕ)(A:E3→ℝ)(z:ℝ) := ∫ ξ:E3,A ξ*(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)
def packetSpectralMoment (A:E3→ℝ) (a:ℝ) := ∫ ξ:E3,A ξ*(physicalFrequencySq ξ)^a

@[fun_prop] theorem amplitude_meas {g θ:E3→ℝ}(hg:Measurable g)(ht:Measurable θ)(x:E3) : Measurable (spectralAmplitude g θ x) := by unfold spectralAmplitude phasedCos; fun_prop
theorem amplitude_abs (g θ:E3→ℝ)(x ξ:E3) : |spectralAmplitude g θ x ξ| ≤ |g ξ| := by
  rw [spectralAmplitude,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (phasedCos_bound _ _ _)
theorem amplitude_integrable {g θ:E3→ℝ}(hg:Integrable g)(ht:Measurable θ)(x:E3) :
    Integrable (spectralAmplitude g θ x) :=
  hg.mul_bdd (show Measurable (phasedCos θ x) by unfold phasedCos;fun_prop).aestronglyMeasurable (Eventually.of_forall (fun _=>phasedCos_bound _ _ _))
theorem amplitude_moment {g θ:E3→ℝ}{a:ℝ}(hg:Measurable g)(ht:Measurable θ)(x:E3)(hw:HasSpectralMoment g a) :
    HasSpectralMoment (spectralAmplitude g θ x) a := by
  apply hw.mono' (show Measurable (fun ξ:E3=>|spectralAmplitude g θ x ξ| *physicalFrequencySq ξ^a) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun ξ=>by rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (rpow_nonneg (frequency_nonneg _) _))]; exact mul_le_mul_of_nonneg_right (amplitude_abs ..) (rpow_nonneg (frequency_nonneg _) _))
theorem amplitude_logMoment {g θ:E3→ℝ}{a:ℝ}(hg:Measurable g)(ht:Measurable θ)(x:E3)(hw:HasLogSpectralMoment g a) :
    HasLogSpectralMoment (spectralAmplitude g θ x) a := by
  apply hw.mono' (show Measurable (fun ξ:E3=>(|spectralAmplitude g θ x ξ| * physicalFrequencySq ξ^a)*(1+|log (physicalFrequencySq ξ)|)) by fun_prop).aestronglyMeasurable
  refine Eventually.of_forall (fun ξ=>?_)
  have hp := rpow_nonneg (frequency_nonneg ξ) a
  have hlog : 0≤1+|log (physicalFrequencySq ξ)| := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hp) hlog)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (amplitude_abs ..) hp) hlog
theorem moment_of_logMoment {A:E3→ℝ}{a:ℝ}(hA:Measurable A)(h:HasLogSpectralMoment A a) : HasSpectralMoment A a := by
  apply h.mono' (show Measurable (fun ξ:E3=>|A ξ| *physicalFrequencySq ξ^a) by fun_prop).aestronglyMeasurable
  refine Eventually.of_forall (fun ξ=>?_)
  have hp:=mul_nonneg (abs_nonneg (A ξ)) (rpow_nonneg (frequency_nonneg ξ) a)
  rw [Real.norm_of_nonneg hp];exact le_mul_of_one_le_right hp (by linarith [abs_nonneg (log (physicalFrequencySq ξ))])

theorem max_pow_moment {w a:ℝ}(hw:0≤w)(n:ℕ)(hn:(n:ℝ)≤a) : (max 1 w)^n≤1+w^a := by
  by_cases h:1≤w
  · rw [max_eq_right h,←rpow_natCast];linarith [rpow_le_rpow_of_exponent_le h hn]
  · rw [max_eq_left (le_of_not_ge h),one_pow];linarith [rpow_nonneg hw a]
theorem max_product_bound {w t:ℝ}(_hw:0≤w)(ht:0≤t) : max 1 (w*t) ≤ max 1 w*max 1 t := by
  apply max_le;exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  exact mul_le_mul (le_max_right ..) (le_max_right ..) ht (zero_le_one.trans (le_max_left ..))

/-- Integrability of every individual subtraction polynomial under just the
corresponding power moment. -/
theorem packetLocal_integrable {s a:ℝ}(n:ℕ)(hna:(n:ℝ)≤a){A:E3→ℝ}
    (hA:Measurable A)(hi:Integrable A)(hw:HasSpectralMoment A a)(z:ℝ) :
    Integrable (fun ξ:E3=>A ξ*(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)) := by
  obtain ⟨C,hC,hbound⟩:=counterPolynomial_evaluation_bound s n
  have hdom := (hi.norm.add hw).mul_const (C*(max 1 (z^2))^n)
  apply hdom.mono' (show Measurable (fun ξ:E3=>A ξ*(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)) by
    apply hA.mul;apply (counterPolynomial s n).continuous.measurable.comp;fun_prop).aestronglyMeasurable
  refine Eventually.of_forall (fun ξ=>?_)
  let w:=physicalFrequencySq ξ; have hp : 0≤w := frequency_nonneg _
  have hE := hbound (w*z^2) (mul_nonneg hp (sq_nonneg _))
  have hP := pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) (max_product_bound hp (sq_nonneg z)) n
  rw [mul_pow] at hP
  have hm := max_pow_moment hp n hna
  change |A ξ*(counterPolynomial s n).eval (w*z^2)| ≤ (|A ξ|+|A ξ| *w^a)*(C*(max 1 (z^2))^n)
  rw [abs_mul]
  calc
    _ ≤ |A ξ| *(C*((max 1 w)^n*(max 1 (z^2))^n)) := mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hP hC)) (abs_nonneg _)
    _ ≤ |A ξ| *(C*((1+w^a)*(max 1 (z^2))^n)) := by gcongr
    _ = _ := by ring

private theorem profile_packet_integrable {a:ℝ}(ha:0<a){A:E3→ℝ}(_hA:Measurable A)(hi:Integrable A)(z:ℝ) :
    Integrable (fun ξ:E3=>A ξ*modeProfile a (physicalFrequencySq ξ*z^2)) := by
  apply hi.mul_bdd ((modeProfile_measurable a).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop)).aestronglyMeasurable
  refine Eventually.of_forall (fun ξ=>?_)
  have H:=modeProfile_mem_unit ha (mul_nonneg (frequency_nonneg ξ) (sq_nonneg z));exact (abs_of_nonneg H.1).le.trans H.2

theorem normalized_profile_meas (s:ℝ)(n:ℕ) : Measurable (normalizedProfileRemainder s n) := by
  unfold normalizedProfileRemainder;apply Measurable.div;exact (modeProfile_measurable _).sub (counterPolynomial s n).continuous.measurable
  fun_prop

/-- Exact finite-z field after subtracting the local spectral polynomial; the
identity holds before taking limits, including for rough L¹ Fourier sources. -/
theorem finite_packet_remainder {s z:ℝ}(hs:0<s)(hz:0<z)(n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasSpectralMoment g (s+n)) :
    (z^(3/2+(s+n)-3)*sourcedField (3/2+(s+n)) (fourierPacket g θ) x z-
       packetLocalPolynomial s n (spectralAmplitude g θ x) z)/z^(2*(s+n))=
    ∫ξ:E3,(spectralAmplitude g θ x ξ*(physicalFrequencySq ξ)^(s+n))*
      normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2) := by
  let a:=s+n;let A:=spectralAmplitude g θ x
  have ha:0<a := by dsimp[a];positivity
  have hAm:=amplitude_meas hgm hθ x;have hAi:=amplitude_integrable hg hθ x
  have hl:=packetLocal_integrable (s:=s) n (show (n:ℝ)≤a by dsimp[a];linarith) hAm hAi (amplitude_moment hgm hθ x hw) z
  rw [finite_packet_profile ha hz x hg hθ]
  change ((∫ξ:E3,A ξ*modeProfile a (physicalFrequencySq ξ*z^2))-(∫ξ:E3,A ξ*(counterPolynomial s n).eval (physicalFrequencySq ξ*z^2)))/z^(2*a)=_
  rw [←integral_sub (profile_packet_integrable ha hAm hAi z) hl,←integral_div]
  apply integral_congr_ae;filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
  have hpow:(w*z^2)^a=w^a*z^(2*a) := by rw [Real.mul_rpow hp.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];norm_num
  change (A ξ*modeProfile a (w*z^2)-A ξ*(counterPolynomial s n).eval (w*z^2))/z^(2*a)=
    (A ξ*w^a)*((modeProfile a (w*z^2)-(counterPolynomial s n).eval (w*z^2))/(w*z^2)^a)
  rw [hpow];field_simp[(rpow_pos_of_pos hp a).ne',(rpow_pos_of_pos hz (2*a)).ne']

/-- DCT for the entire subtracted noninteger spectral family. -/
theorem integrated_fractional_profile {s:ℝ}(hs:0<s)(hs':s<1)(n:ℕ){A:E3→ℝ}(hA:Measurable A)(hw:HasSpectralMoment A (s+n)):
    Tendsto (fun z:ℝ=>∫ξ:E3,(A ξ*(physicalFrequencySq ξ)^(s+n))*normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2))
    (𝓝[>] 0) (𝓝 (packetSpectralMoment A (s+n)*(Gamma (-(s+n))/Gamma (s+n)))) := by
  let a:=s+n;let L:=Gamma (-a)/Gamma a
  obtain ⟨M,hM,hb⟩:=fractional_remainder_bounded hs hs' n
  have Hd:=tendsto_integral_filter_of_dominated_convergence (l:=𝓝[>](0:ℝ))
    (F:=fun (z:ℝ) (ξ:E3) => (A ξ*(physicalFrequencySq ξ)^a)*normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2))
    (f:=fun ξ:E3=>(A ξ*(physicalFrequencySq ξ)^a)*L) (fun ξ:E3=>(|A ξ| *(physicalFrequencySq ξ)^a)*M)
    (Eventually.of_forall (fun z=> (show Measurable (fun ξ:E3=>(A ξ*(physicalFrequencySq ξ)^a)*normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2)) by
      exact (show Measurable (fun ξ:E3=>A ξ*(physicalFrequencySq ξ)^a) by fun_prop).mul ((normalized_profile_meas s n).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop))).aestronglyMeasurable)) (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
        have hp:=frequency_pos hξ
        rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos hp a)]
        exact mul_le_mul_of_nonneg_left (hb _ (mul_pos hp (sq_pos_of_pos (show 0<z from hz)))) (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hp a).le))
    (hw.mul_const M) (by
      filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
      exact ((profile_counterterm_tower hs hs' n).comp (frequency_cutoff_tendsto (frequency_pos hξ))).const_mul _)
  rwa [integral_mul_const] at Hd

theorem fractional_packet_field {s:ℝ}(hs:0<s)(hs':s<1)(n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasSpectralMoment g (s+n)) :
    Tendsto (fun z:ℝ=>(z^(3/2+(s+n)-3)*sourcedField (3/2+(s+n)) (fourierPacket g θ) x z-
       packetLocalPolynomial s n (spectralAmplitude g θ x) z)/z^(2*(s+n)))
      (𝓝[>]0) (𝓝 (packetSpectralMoment (spectralAmplitude g θ x) (s+n)*(Gamma (-(s+n))/Gamma (s+n)))) := by
  apply (integrated_fractional_profile hs hs' n (amplitude_meas hgm hθ x) (amplitude_moment hgm hθ x hw)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (finite_packet_remainder hs hz n x hgm hg hθ hw).symm

theorem weighted_power_integrable {A:E3→ℝ}{a:ℝ}(hA:Measurable A)(hw:HasSpectralMoment A a) :
    Integrable (fun ξ:E3=>A ξ*(physicalFrequencySq ξ)^a) := by
  apply hw.mono' (show Measurable (fun ξ:E3=>A ξ*physicalFrequencySq ξ^a) by fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (fun ξ=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg (frequency_nonneg ξ) a)])

theorem packet_remainder_integrable {s z:ℝ}(hs:0<s)(hz:0<z)(n:ℕ){A:E3→ℝ}(hA:Measurable A)(hi:Integrable A)(hw:HasSpectralMoment A (s+n)) :
    Integrable (fun ξ:E3=>(A ξ*(physicalFrequencySq ξ)^(s+n))*normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2)) := by
  let a:=s+n;have ha:0<a:=by dsimp[a];positivity
  have hi' := ((profile_packet_integrable ha hA hi z).sub (packetLocal_integrable (s:=s) n (show (n:ℝ)≤a by dsimp[a];linarith) hA hi hw z)).div_const (z^(2*a))
  apply hi'.congr
  filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
  let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
  have hp':(w*z^2)^a=w^a*z^(2*a) := by rw [Real.mul_rpow hp.le (sq_nonneg _),←rpow_natCast z 2,←rpow_mul hz.le];norm_num
  change (A ξ*modeProfile a (w*z^2)-A ξ*(counterPolynomial s n).eval (w*z^2))/z^(2*a)=
    (A ξ*w^a)*((modeProfile a (w*z^2)-(counterPolynomial s n).eval (w*z^2))/(w*z^2)^a)
  rw [hp'];field_simp[(rpow_pos_of_pos hp a).ne',(rpow_pos_of_pos hz (2*a)).ne']

/-- Continuous-frequency finite part at integer order m=n+1. Logarithmic
spectral growth is admitted; no UV cutoff and no finite frequency set. -/
theorem integrated_integer_profile (n:ℕ){A:E3→ℝ}(hA:Measurable A)(hw:HasLogSpectralMoment A (1+n)) :
    Tendsto (fun z:ℝ=>∫ξ:E3,(A ξ*(physicalFrequencySq ξ)^(1+(n:ℝ)))*
        (normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2)-2*logCoefficient n*log z)) (𝓝[>] 0)
      (𝓝 (∫ξ:E3,(A ξ*(physicalFrequencySq ξ)^(1+(n:ℝ)))*(logCoefficient n*
        (log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-(harmonic (n+1):ℝ))))) := by
  let a:=1+(n:ℝ);let c:=logCoefficient n
  let L:=c*(2*eulerMascheroniConstant-(harmonic (n+1):ℝ))
  have hb0 : Tendsto (fun b:ℝ=>normalizedProfileRemainder 1 n b-c*log b) (𝓝[>] 0) (𝓝 L) := by
    apply (integer_profile_finite_part n).congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    unfold normalizedProfileRemainder;dsimp[c];field_simp [(rpow_pos_of_pos (show 0<b from hb) (1+(n:ℝ))).ne']
  obtain ⟨M,hM,hb⟩:=integer_remainder_bounded n
  have hl (w z:ℝ)(hp:0<w)(hz:0<z):log (w*z^2)=log w+2*log z := by rw [log_mul hp.ne' (sq_pos_of_pos hz).ne',log_pow];norm_num
  have hzb (z w:ℝ)(hz:0<z)(hu:z≤1)(hp:0<w):
      |normalizedProfileRemainder 1 n (w*z^2)-2*c*log z|≤(1+|log w|)*(M+2*|c|) := by
    have hb':=hb (w*z^2) (mul_pos hp (sq_pos_of_pos hz))
    have he: normalizedProfileRemainder 1 n (w*z^2)-2*c*log z=
        (normalizedProfileRemainder 1 n (w*z^2)-c*log (w*z^2))+c*log w := by rw [hl w z hp hz];ring
    have hlog : max 0 (log (w*z^2))≤|log w| := by
      apply max_le (abs_nonneg _);rw [hl w z hp hz];linarith [le_abs_self (log w),log_nonpos hz.le hu]
    rw [he];apply (abs_add_le ..).trans;rw [abs_mul]
    change |normalizedProfileRemainder 1 n (w*z^2)-c*log (w*z^2)|≤M+|c| *max 0 (log (w*z^2)) at hb'
    nlinarith only [hb',mul_le_mul_of_nonneg_left hlog (abs_nonneg c),mul_nonneg hM (abs_nonneg (log w)),abs_nonneg c]
  have hAA : Measurable (fun ξ:E3=>A ξ*physicalFrequencySq ξ^a) := by fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ:E3=>((|A ξ| *(physicalFrequencySq ξ)^a)*(1+|log (physicalFrequencySq ξ)|))*(M+2*|c|))
  · exact Eventually.of_forall (fun z=>(hAA.mul (((normalized_profile_meas 1 n).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop)).sub measurable_const)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z hz hu
    filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    change |A ξ*w^a*(normalizedProfileRemainder 1 n (w*z^2)-2*c*log z)| ≤ ((|A ξ| *w^a)*(1+|log w|))*(M+2*|c|)
    rw [abs_mul,abs_mul,abs_of_pos (rpow_pos_of_pos hp a),mul_assoc (|A ξ| *w^a)]
    exact mul_le_mul_of_nonneg_left (hzb z w hz hu.le hp) (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hp a).le)
  · exact hw.mul_const _
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    have hh:=((hb0.comp (frequency_cutoff_tendsto hp)).add_const (c*log w)).const_mul (A ξ*w^a)
    have hc : L+c*log w=c*(log w+2*eulerMascheroniConstant-(harmonic (n+1):ℝ)) := by unfold L;ring
    change Tendsto _ _ (𝓝 ((A ξ*w^a)*(c*(log w+2*eulerMascheroniConstant-(harmonic (n+1):ℝ)))))
    rw [←hc];apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (A ξ*w^a)*(normalizedProfileRemainder 1 n (w*z^2)-c*log (w*z^2)+c*log w)=(A ξ*w^a)*(normalizedProfileRemainder 1 n (w*z^2)-2*c*log z)
    rw [hl w z hp hz];ring

theorem integer_packet_field (n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasLogSpectralMoment g (1+n)) :
    Tendsto (fun z:ℝ=>(z^(3/2+(1+(n:ℝ))-3)*sourcedField (3/2+(1+n)) (fourierPacket g θ) x z-
       packetLocalPolynomial 1 n (spectralAmplitude g θ x) z)/z^(2*(1+(n:ℝ)))-
      packetSpectralMoment (spectralAmplitude g θ x) (1+n)*(2*logCoefficient n*log z))
      (𝓝[>]0) (𝓝 (∫ξ:E3,(spectralAmplitude g θ x ξ*(physicalFrequencySq ξ)^(1+(n:ℝ)))*
        (logCoefficient n*(log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-(harmonic (n+1):ℝ))))) := by
  let A:=spectralAmplitude g θ x;let a:=1+(n:ℝ);let c:=logCoefficient n
  have hAm:=amplitude_meas hgm hθ x;have hAi:=amplitude_integrable hg hθ x
  have hAg:=amplitude_logMoment hgm hθ x hw
  have hA:=moment_of_logMoment hAm hAg
  apply (integrated_integer_profile n hAm hAg).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [finite_packet_remainder zero_lt_one hz n x hgm hg hθ (moment_of_logMoment hgm hw)]
  change (∫ξ:E3,(A ξ*physicalFrequencySq ξ^a)*(normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2)-2*c*log z))=
    (∫ξ:E3,(A ξ*physicalFrequencySq ξ^a)*normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2))-
      (∫ξ:E3,A ξ*physicalFrequencySq ξ^a)*(2*c*log z)
  rw [←integral_mul_const,←integral_sub (packet_remainder_integrable zero_lt_one hz n hAm hAi hA) ((weighted_power_integrable hAm hA).mul_const _)]
  apply integral_congr_ae;exact Eventually.of_forall (fun ξ=>by dsimp only;ring)

#print axioms fractional_packet_field
#print axioms integer_packet_field
end
end AdS4CFT3.Scalar
