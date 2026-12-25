import AdS4CFT3.ScalarPacketMomentum

/-! Boundary Dirichlet-to-Neumann maps on the full continuum of momentum
data, with the precise power or power-log absolute moment. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter Polynomial
open scoped Topology
noncomputable section

private def shiftAmp (A:E3→ℝ)(ξ:E3) := A ξ*physicalFrequencySq ξ
private theorem shiftMeas {A:E3→ℝ}(hA:Measurable A) : Measurable (shiftAmp A) := hA.mul physicalFrequencySq_measurable
private theorem shifted {a:ℝ}(ha:0<a)(A:E3→ℝ)(ξ:E3):
    shiftAmp A ξ*physicalFrequencySq ξ^a=A ξ*physicalFrequencySq ξ^(a+1) := by
  rw [rpow_add_one' (frequency_nonneg ξ) (show a+1≠0 by linarith)];unfold shiftAmp;ring
private theorem shifted_abs {a:ℝ}(ha:0<a)(A:E3→ℝ)(ξ:E3):
    |shiftAmp A ξ| *physicalFrequencySq ξ^a=|A ξ| *physicalFrequencySq ξ^(a+1) := by
  rw [shiftAmp,abs_mul,abs_of_nonneg (frequency_nonneg ξ),rpow_add_one' (frequency_nonneg ξ) (show a+1≠0 by linarith)];ring
private theorem shiftedMoment {a:ℝ}(ha:0<a){A:E3→ℝ}(hw:HasSpectralMoment A (a+1)) : HasSpectralMoment (shiftAmp A) a :=
  hw.congr (Eventually.of_forall (fun ξ=>(shifted_abs ha A ξ).symm))
private theorem shiftedLogMoment {a:ℝ}(ha:0<a){A:E3→ℝ}(hw:HasLogSpectralMoment A (a+1)) : HasLogSpectralMoment (shiftAmp A) a :=
  hw.congr (Eventually.of_forall (fun ξ=>by dsimp only;rw[shifted_abs ha]))
private theorem shiftedIntegrable {a:ℝ}(ha:0<a){A:E3→ℝ}(hA:Measurable A)(hi:Integrable A)(hw:HasSpectralMoment A (a+1)) : Integrable (shiftAmp A) := by
  apply (hi.norm.add hw).mono' (shiftMeas hA).aestronglyMeasurable
  refine Eventually.of_forall (fun ξ=>?_)
  let w:=physicalFrequencySq ξ;have hp:0≤w:=frequency_nonneg ξ
  have H:=max_pow_moment hp 1 (show (1:ℝ)≤a+1 by linarith)
  rw [pow_one] at H
  change |A ξ*w|≤|A ξ|+|A ξ| *w^(a+1)
  rw [abs_mul,abs_of_nonneg hp];linarith only [mul_le_mul_of_nonneg_left ((le_max_right 1 w).trans H) (abs_nonneg (A ξ))]

/-- The noninteger inward canonical multiplier on an arbitrary L¹ source
packet with finite 2a-th absolute frequency moment. The radial differential
operator was applied before the limit. -/
theorem canonical_fractional_packet_tower {s:ℝ}(hs:0<s)(hs':s<1)(n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasSpectralMoment g (s+n)) :
    Tendsto (packetCanonicalMomentum s n g θ x) (𝓝[>]0)
      (𝓝 ((2*(s+n)*(Gamma (-(s+n))/Gamma (s+n)))*packetSpectralMoment (spectralAmplitude g θ x) (s+n))) := by
  let A:=spectralAmplitude g θ x;have hAm:=amplitude_meas hgm hθ x
  cases n with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hw ⊢
    have H:=canonical_fourier_packet hs hs' x hgm hg hθ hw
    have hΓ (ξ:E3): spectralResponse s ξ=(Gamma (-s)/Gamma s)*(physicalFrequencySq ξ)^s := by
      unfold spectralResponse physicalFrequencySq;rw [show 1-s= -s+1 by ring,Gamma_add_one (neg_ne_zero.mpr hs.ne')];field_simp[hs.ne']
    have he:(∫ξ:E3,g ξ*spectralResponse s ξ*phasedCos θ x ξ)=(Gamma (-s)/Gamma s)*packetSpectralMoment A s := by
      unfold packetSpectralMoment;rw [←integral_const_mul];apply integral_congr_ae;refine Eventually.of_forall (fun ξ=>?_);dsimp only;rw [hΓ];unfold A spectralAmplitude;ring
    rw [he,←mul_assoc] at H
    apply H.congr';filter_upwards [self_mem_nhdsWithin] with z hz using (packet_base_momentum hz x g θ).symm
  | succ n =>
    let a:=s+n;have ha:0<a:=by dsimp[a];positivity
    have ha1:0<a+1:=by linarith
    have hcast:s+((n+1:ℕ):ℝ)=a+1:=by dsimp[a];push_cast;ring
    rw [hcast] at hw ⊢
    have H:= (integrated_fractional_profile hs hs' n (shiftMeas hAm) (shiftedMoment ha (amplitude_moment hgm hθ x hw))).const_mul (-2/a)
    have hshift: packetSpectralMoment (shiftAmp A) a=packetSpectralMoment A (a+1) := by unfold packetSpectralMoment;simp_rw [shifted ha]
    have hc:(-2/a)*(packetSpectralMoment A (a+1)*(Gamma (-a)/Gamma a))=
        (2*(a+1)*(Gamma (-(a+1))/Gamma (a+1)))*packetSpectralMoment A (a+1) := by
      rw [Gamma_add_one ha.ne',show -a= -(a+1)+1 by ring,Gamma_add_one (neg_ne_zero.mpr ha1.ne')];field_simp[ha.ne',(Gamma_pos_of_pos ha).ne']
    change Tendsto _ _ (𝓝 ((-2/a)*(packetSpectralMoment (shiftAmp A) a*(Gamma (-a)/Gamma a)))) at H
    rw [hshift,hc] at H;apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [packet_raised_momentum hs hz n x hgm hg hθ hw]
    change (-2/a)*(∫ξ:E3,shiftAmp A ξ*physicalFrequencySq ξ^a*normalizedProfileRemainder s n (physicalFrequencySq ξ*z^2))=_
    simp_rw [shifted ha];rfl

def packetLogMoment (A:E3→ℝ)(a H:ℝ) := ∫ξ:E3,A ξ*(physicalFrequencySq ξ)^a*(log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-H)

/-- Every resonance above the first, for genuinely noncompact frequency
packets: a fixed Euler/harmonic contact term adds to the nonlocal log symbol. -/
theorem canonical_integer_raised_packet (n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasLogSpectralMoment g (1+(n:ℝ)+1)) :
    Tendsto (fun z:ℝ=>packetCanonicalMomentum 1 (n+1) g θ x z-
      packetSpectralMoment (spectralAmplitude g θ x) (1+(n:ℝ)+1)*(4*(1+(n:ℝ)+1)*logCoefficient (n+1)*log z))
      (𝓝[>]0) (𝓝 ((2*(1+(n:ℝ)+1)*logCoefficient (n+1))*
        packetLogMoment (spectralAmplitude g θ x) (1+(n:ℝ)+1) (harmonic (n+1)))) := by
  let a:=1+(n:ℝ);let c:=logCoefficient n;let d:=logCoefficient (n+1);let A:=spectralAmplitude g θ x
  have ha:0<a:=by dsimp[a];positivity
  have ha1:0<a+1:=by linarith
  have hd:d= -c/(a*(a+1)) := by dsimp[d,c,a];rw[logCoefficient_step];ring
  have hAm:=amplitude_meas hgm hθ x;have hAi:=amplitude_integrable hg hθ x
  have haw:=amplitude_logMoment hgm hθ x hw
  have hA1:=moment_of_logMoment hAm haw
  have hshift:=shiftedLogMoment ha haw
  have hsm:=shiftMeas hAm;have hsi:=shiftedIntegrable ha hAm hAi hA1
  have hs0:=moment_of_logMoment hsm hshift
  have H:=(integrated_integer_profile n hsm hshift).const_mul (-2/a)
  have hval:(∫ξ:E3,(shiftAmp A ξ*physicalFrequencySq ξ^a)*(c*(log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-(harmonic (n+1):ℝ))))=
      c*packetLogMoment A (a+1) (harmonic (n+1)) := by
    unfold packetLogMoment;rw[←integral_const_mul];apply integral_congr_ae;refine Eventually.of_forall (fun ξ=>?_);dsimp only;rw [shifted ha];ring
  change Tendsto _ _ (𝓝 ((-2/a)*(∫ξ:E3,(shiftAmp A ξ*physicalFrequencySq ξ^a)*(c*(log (physicalFrequencySq ξ)+2*eulerMascheroniConstant-(harmonic (n+1):ℝ)))))) at H
  have hc:(-2/a)*c=2*(a+1)*d := by rw [hd];field_simp[ha.ne',ha1.ne']
  rw [hval,←mul_assoc,hc] at H;apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [packet_raised_momentum zero_lt_one hz n x hgm hg hθ (moment_of_logMoment hgm hw)]
  have eqInt : (∫ξ:E3,(shiftAmp A ξ*physicalFrequencySq ξ^a)*(normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2)-2*c*log z))=
      (∫ξ:E3,A ξ*physicalFrequencySq ξ^(a+1)*normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2))-packetSpectralMoment A (a+1)*(2*c*log z) := by
    calc
      _ = (∫ξ:E3,(shiftAmp A ξ*physicalFrequencySq ξ^a)*normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2))-
          (∫ξ:E3,shiftAmp A ξ*physicalFrequencySq ξ^a)*(2*c*log z) := by
          rw [←integral_mul_const,←integral_sub (packet_remainder_integrable zero_lt_one hz n hsm hsi hs0) ((weighted_power_integrable hsm hs0).mul_const _)]
          apply integral_congr_ae;exact Eventually.of_forall (fun ξ=>by dsimp only;ring)
      _ = _ := by simp_rw[shifted ha];rfl
  change (-2/a)*(∫ξ:E3,(shiftAmp A ξ*physicalFrequencySq ξ^a)*(normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2)-2*c*log z))=
    (-2/a)*(∫ξ:E3,A ξ*physicalFrequencySq ξ^(a+1)*normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2))-packetSpectralMoment A (a+1)*(4*(a+1)*d*log z)
  rw [eqInt];generalize (∫ξ:E3,A ξ*physicalFrequencySq ξ^(a+1)*normalizedProfileRemainder 1 n (physicalFrequencySq ξ*z^2))=T
  generalize packetSpectralMoment A (a+1)=V
  rw [hd];field_simp[ha.ne',ha1.ne'];ring

private theorem first_slope_bound :
    ∃M:ℝ, 0≤M ∧ ∀ b>0, |deriv (modeProfile 1) b-log b|≤M+max 0 (log b) := by
  let L:=2*eulerMascheroniConstant
  have hev:=resonant_slope_constant.norm.eventually_lt_const (show ‖L‖<‖L‖+1 by linarith)
  obtain ⟨δ,hδ,hd⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  let M:=max (|L|+1) (1/δ+|log δ|)
  have hsmall:|L|+1≤M:=le_max_left ..;have hbig:1/δ+|log δ|≤M:=le_max_right ..
  refine ⟨M,le_trans (by positivity) hsmall,fun b hb=>?_⟩
  by_cases h:b<δ
  · exact (hd ⟨hb,h⟩).le.trans (hsmall.trans (le_add_of_nonneg_right (le_max_left ..)))
  · have hdb:=le_of_not_gt h
    have hdv:|deriv (modeProfile 1) b|≤1/δ := (modeProfile_slope_control zero_lt_one hb).2.trans (one_div_le_one_div_of_le hδ hdb)
    apply (abs_sub _ _).trans
    have hlog: |log b|≤ |log δ|+max 0 (log b) := by
      rw [abs_le];constructor
      · linarith [neg_abs_le (log δ),le_max_left 0 (log b),log_le_log hδ hdb]
      · linarith [abs_nonneg (log δ),le_max_right 0 (log b)]
    linarith

private theorem integrated_first_slope {A:E3→ℝ}(hA:Measurable A)(hw:HasLogSpectralMoment A 1) :
    Tendsto (fun z:ℝ=>∫ξ:E3,(A ξ*physicalFrequencySq ξ)*(deriv (modeProfile 1) (physicalFrequencySq ξ*z^2)-2*log z))
      (𝓝[>]0) (𝓝 (packetLogMoment A 1 0)) := by
  obtain ⟨M,hM,hb⟩:=first_slope_bound
  have hl (z w:ℝ)(hz:0<z)(hp:0<w):log (w*z^2)=log w+2*log z := by rw [log_mul hp.ne' (sq_pos_of_pos hz).ne',log_pow];norm_num
  have hzb (z w:ℝ)(hz:0<z)(hu:z≤1)(hp:0<w):
      |deriv (modeProfile 1) (w*z^2)-2*log z|≤(1+|log w|)*(M+2) := by
    have hb':=hb (w*z^2) (mul_pos hp (sq_pos_of_pos hz))
    have he:deriv (modeProfile 1) (w*z^2)-2*log z=(deriv (modeProfile 1) (w*z^2)-log (w*z^2))+log w := by rw [hl z w hz hp];ring
    have hmax:max 0 (log (w*z^2))≤|log w| := by apply max_le (abs_nonneg _);rw [hl z w hz hp];linarith [le_abs_self (log w),log_nonpos hz.le hu]
    rw [he];apply (abs_add_le ..).trans;nlinarith only [hb',hmax,mul_nonneg (abs_nonneg (log w)) hM]
  unfold packetLogMoment;simp only [rpow_one,sub_zero]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ:E3=>((|A ξ| *physicalFrequencySq ξ^((1:ℝ)))*(1+|log (physicalFrequencySq ξ)|))*(M+2))
  · exact Eventually.of_forall (fun z=>((hA.mul physicalFrequencySq_measurable).mul
      (((modeProfile_deriv_meas 1).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop)).sub measurable_const)).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with z hz hu
    filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    change |A ξ*w*(deriv (modeProfile 1) (w*z^2)-2*log z)| ≤ ((|A ξ| *w^(1:ℝ))*(1+|log w|))*(M+2)
    rw [rpow_one,abs_mul,abs_mul,abs_of_pos hp,mul_assoc (|A ξ| *w)]
    exact mul_le_mul_of_nonneg_left (hzb z w hz hu.le hp) (mul_nonneg (abs_nonneg _) hp.le)
  · exact hw.mul_const _
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    have H:=((resonant_slope_constant.comp (frequency_cutoff_tendsto hp)).add_const (log w)).const_mul (A ξ*w)
    rw [add_comm (2*eulerMascheroniConstant) (log w)] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (A ξ*w)*(deriv (modeProfile 1) (w*z^2)-log (w*z^2)+log w)=(A ξ*w)*(deriv (modeProfile 1) (w*z^2)-2*log z)
    rw [hl z w hz hp];ring

private theorem canonical_first_packet (x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasLogSpectralMoment g 1) :
    Tendsto (fun z:ℝ=>packetCanonicalMomentum 1 0 g θ x z-packetSpectralMoment (spectralAmplitude g θ x) 1*(4*log z))
      (𝓝[>]0) (𝓝 (2*packetLogMoment (spectralAmplitude g θ x) 1 0)) := by
  let A:=spectralAmplitude g θ x
  have hAm:=amplitude_meas hgm hθ x;have hAi:=amplitude_integrable hg hθ x
  have haw:=amplitude_logMoment hgm hθ x hw
  have hwi:Integrable (fun ξ:E3=>A ξ*physicalFrequencySq ξ) := by simpa only [rpow_one] using weighted_power_integrable hAm (moment_of_logMoment hAm haw)
  apply ((integrated_first_slope hAm haw).const_mul 2).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp:0<z:=hz
  let B:=fun ξ:E3=>A ξ*deriv (modeProfile 1) (physicalFrequencySq ξ*z^2)*(physicalFrequencySq ξ*(2*z))
  have hBi:Integrable B := (packet_radial_derivative zero_lt_one hp hAm hAi).1
  have he (ξ:E3): B ξ/(2*z)=(A ξ*physicalFrequencySq ξ)*deriv (modeProfile 1) (physicalFrequencySq ξ*z^2) := by
    unfold B;field_simp[hp.ne']
  have hDi:Integrable (fun ξ:E3=>(A ξ*physicalFrequencySq ξ)*deriv (modeProfile 1) (physicalFrequencySq ξ*z^2)) := (hBi.div_const (2*z)).congr (Eventually.of_forall he)
  have ih:(∫ξ:E3,(A ξ*physicalFrequencySq ξ)*deriv (modeProfile 1) (physicalFrequencySq ξ*z^2))=(∫ξ:E3,B ξ)/(2*z) := by
    rw [←integral_div];exact integral_congr_ae (Eventually.of_forall (fun ξ=>(he ξ).symm))
  rw [packet_base_momentum hp,packet_raw_response zero_lt_one hp x hgm hg hθ,show 4-2*(3/2+(1:ℝ))= -1 by norm_num,rpow_neg_one]
  change 2*(∫ξ:E3,(A ξ*physicalFrequencySq ξ)*(deriv (modeProfile 1) (physicalFrequencySq ξ*z^2)-2*log z))=
      z⁻¹*(∫ξ:E3,B ξ)-packetSpectralMoment A 1*(4*log z)
  have heint:(∫ξ:E3,(A ξ*physicalFrequencySq ξ)*(deriv (modeProfile 1) (physicalFrequencySq ξ*z^2)-2*log z))=
      (∫ξ:E3,B ξ)/(2*z)-packetSpectralMoment A 1*(2*log z) := by
    rw [←ih,packetSpectralMoment];simp only [rpow_one]
    rw [←integral_mul_const,←integral_sub hDi (hwi.mul_const _)];apply integral_congr_ae;exact Eventually.of_forall (fun ξ=>by dsimp only;ring)
  rw [heint];field_simp[hp.ne'];ring

/-- All positive integer resonances, including the exceptional lowest order
m=1 with its distinct Schwinger-log slope. Finite polynomial counterterms,
actual radial logarithm and finite local/nonlocal pieces are kept separate. -/
theorem canonical_integer_packet_tower (n:ℕ)(x:E3){g θ:E3→ℝ}
    (hgm:Measurable g)(hg:Integrable g)(hθ:Measurable θ)(hw:HasLogSpectralMoment g (1+(n:ℝ))) :
    Tendsto (fun z:ℝ=>packetCanonicalMomentum 1 n g θ x z-
      packetSpectralMoment (spectralAmplitude g θ x) (1+(n:ℝ))*(4*(1+(n:ℝ))*logCoefficient n*log z))
      (𝓝[>]0) (𝓝 ((2*(1+(n:ℝ))*logCoefficient n)*
        packetLogMoment (spectralAmplitude g θ x) (1+(n:ℝ)) (harmonic n))) := by
  cases n with
  | zero =>
    norm_num [logCoefficient] at hw ⊢
    exact canonical_first_packet x hgm hg hθ hw
  | succ n =>
    have he:1+((n+1:ℕ):ℝ)=1+(n:ℝ)+1:=by push_cast;ring
    rw [he] at hw ⊢
    exact canonical_integer_raised_packet n x hgm hg hθ hw

#print axioms canonical_fractional_packet_tower
#print axioms canonical_integer_packet_tower
end
end AdS4CFT3.Scalar
