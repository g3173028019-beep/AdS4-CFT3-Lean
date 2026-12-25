import AdS4CFT3.ScalarFiniteMode
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Unsubtracted single-frequency resonance, at Δ=5/2 with a physical radial
cutoff, not dimensional regularization. Bounds are uniform in 0<b<1. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
private def expProfile (b t : ℝ) := exp (-t-b/t)
private def logKernel (b t : ℝ) := expProfile b t/t
private def L (b : ℝ) := ∫ t : ℝ in Ioi 0, logKernel b t

private theorem expProfile_le {b t : ℝ} (hb : 0≤b) (ht : 0<t) : expProfile b t≤exp (-t) :=
  Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg hb ht.le))
private theorem LK_nonneg {t : ℝ} (ht : 0≤t) (b : ℝ) : 0≤logKernel b t := div_nonneg (exp_pos _).le ht
private theorem kernel_bound {b t : ℝ} (hb : 0<b) (ht : 0<t) :
    logKernel b t ≤ b⁻¹*exp (-t) := by
  have he : (b/t)*exp (-(b/t)) ≤ 1 := (mul_exp_neg_le_exp_neg_one _).trans (by norm_num)
  have hratio : exp (-(b/t))/t ≤ b⁻¹ := by
    rw [←one_div,div_le_div_iff₀ ht hb]
    field_simp [ht.ne'] at he; nlinarith only [he]
  unfold logKernel expProfile
  rw [sub_eq_add_neg,exp_add,mul_div_assoc,mul_comm b⁻¹]
  exact mul_le_mul_of_nonneg_left hratio (exp_pos _).le

private theorem kernel_integrable {b : ℝ} (hb : 0<b) : IntegrableOn (logKernel b) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).const_mul b⁻¹).mono' (show Measurable (logKernel b) by unfold logKernel expProfile;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  rw [Real.norm_of_nonneg (LK_nonneg (le_of_lt ht) b)]; exact kernel_bound hb ht

private theorem profile_derivative {b : ℝ} (hb : 0<b) : HasDerivAt (modeProfile 1) (-L b) b := by
  have he : modeProfile 1=fun u => ∫ t : ℝ in Ioi 0, expProfile u t := by
    funext u; simp [modeProfile,expProfile]
  rw [he]
  have hmeas (u : ℝ) : Measurable (expProfile u) := by unfold expProfile;fun_prop
  have hdiff (u t : ℝ) : HasDerivAt (fun r : ℝ => expProfile r t) (-logKernel u t) u := by
    apply ((hasDerivAt_const u (-t)).sub ((hasDerivAt_id u).div_const t)).exp.congr_deriv
    unfold logKernel expProfile;simp;ring
  have hf : IntegrableOn (expProfile b) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' (hmeas b).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    change |exp (-t-b/t)| ≤ _; rw [abs_of_pos (exp_pos _)]; exact expProfile_le hb.le ht
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F := expProfile) (F' := fun u t => -logKernel u t)
    (bound:=fun t:ℝ => (b/2)⁻¹*exp (-t)) (Ioi_mem_nhds (show b/2<b by linarith))
    (Eventually.of_forall (fun t => (hmeas t).aestronglyMeasurable)) hf
    (show Measurable (fun t => -logKernel b t) by unfold logKernel expProfile;fun_prop).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
        intro u hu; have hup : 0<u := lt_trans (half_pos hb) hu
        rw [norm_neg,Real.norm_of_nonneg (LK_nonneg (le_of_lt ht) u)]
        exact (kernel_bound hup ht).trans (mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hb) (le_of_lt hu)) (exp_pos _).le))
    ((integrableOn_exp_neg_Ioi 0).const_mul _) (Eventually.of_forall (fun t u _ => hdiff u t))).2
  simpa only [integral_neg,L] using H

/-- Exact finite-cutoff canonical response of one nonzero mode at the
resonance. The right side is a convergent Schwinger integral. -/
theorem resonant_mode_cutoff_formula {ξ : E3} (hξ : ξ≠0) {z : ℝ} (hz : 0<z) :
    subtractedRadialResponse (5/2) (sourcedField (5/2) (cosineSource ξ) 0) z =
      -2*physicalFrequencySq ξ*(∫ t : ℝ in Ioi 0, exp (-t-physicalFrequencySq ξ*z^2/t)/t) := by
  let w := physicalFrequencySq ξ
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have Hf (z : ℝ) (hz : 0<z) : sourcedField (5/2) (cosineSource ξ) 0 z=z^(1/2:ℝ)*modeProfile 1 (w*z^2) := by
    have H := finite_mode_profile (s:=1) (by norm_num) hz ξ
    rw [show 3/(2:ℝ)+1=5/2 by norm_num, show 5/(2:ℝ)-3=-(1/2) by norm_num, rpow_neg hz.le] at H
    rw [←H,←mul_assoc,mul_inv_cancel₀ (rpow_pos_of_pos hz _).ne',one_mul]
  have he : sourcedField (5/2) (cosineSource ξ) 0 =ᶠ[𝓝 z] fun t => t^(1/2:ℝ)*modeProfile 1 (w*t^2) :=
    (lt_mem_nhds hz).mono (fun t ht => Hf t ht)
  have hu : HasDerivAt (fun t : ℝ => w*t^2) (w*(2*z)) z := by
    apply ((hasDerivAt_pow 2 z).const_mul w).congr_deriv;norm_num
  have hv := (profile_derivative (mul_pos hw (sq_pos_of_pos hz))).comp z hu
  have hd := (hasDerivAt_rpow_const (p:=1/2) (Or.inl hz.ne')).mul hv
  rw [subtractedRadialResponse,he.deriv_eq,he.self_of_nhds,show deriv (fun t:ℝ => t^(1/2:ℝ)*modeProfile 1 (w*t^2)) z = (1/2:ℝ)*z^(1/2-1:ℝ)*modeProfile 1 (w*z^2)+z^(1/2:ℝ)*(-L (w*z^2)*(w*(2*z))) from hd.deriv,
    rpow_sub hz (1/2) 1,rpow_one,show (5/2:ℝ)=1/2+2 by norm_num,rpow_add hz]
  change _ = -2*w*L (w*z^2)
  norm_num [Real.rpow_natCast]
  have hroot := (rpow_pos_of_pos hz (1/2)).ne'
  field_simp;ring

/-- The resonance integral differs from −log b by at most 2, uniformly for
all 0<b≤1. On (0,b), (b,1), (1,∞) use respectively the exponential cutoff,
1/t with an integrable error, and the decaying bulk tail. -/
private theorem L_log_bound {b : ℝ} (hb : 0<b) (hb1 : b≤1) : |L b+log b|≤2 := by
  have hi := kernel_integrable hb
  have hib : IntegrableOn (logKernel b) (Ioi b) := hi.mono_set (Ioi_subset_Ioi hb.le)
  have hi1 : IntegrableOn (logKernel b) (Ioi 1) := hib.mono_set (Ioi_subset_Ioi hb1)
  have h0b : IntervalIntegrable (logKernel b) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 (hi.mono_set Ioc_subset_Ioi_self)
  have hbend : IntervalIntegrable (logKernel b) volume b 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb1).2 (hib.mono_set Ioc_subset_Ioi_self)
  have hsplit : L b=(∫t in (0:ℝ)..b,logKernel b t)+(∫t in b..1,logKernel b t)+(∫t in Ioi 1,logKernel b t) := by
    rw [add_assoc, intervalIntegral.integral_interval_add_Ioi hib hi1, intervalIntegral.integral_interval_add_Ioi hi hib]; rfl
  have hsmall0 : 0 ≤ ∫t in (0:ℝ)..b,logKernel b t := intervalIntegral.integral_nonneg hb.le (fun t ht => LK_nonneg ht.1 _)
  have hsmall1 : (∫t in (0:ℝ)..b,logKernel b t) ≤ 1 := by
    calc
      _ ≤ ∫ _t in (0:ℝ)..b,b⁻¹ := intervalIntegral.integral_mono_on_of_le_Ioo hb.le h0b intervalIntegrable_const
        (fun t ht => (kernel_bound hb ht.1).trans (mul_le_of_le_one_right (inv_nonneg.mpr hb.le) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))))
      _ = _ := by simp [intervalIntegral.integral_const,hb.ne']
  have hfar0 : 0≤∫t in Ioi 1,logKernel b t := by
    apply integral_nonneg_of_ae; filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
    exact LK_nonneg (le_trans zero_le_one (le_of_lt ht)) _
  have hfar1 : (∫t in Ioi 1,logKernel b t) ≤ 1 := by
    calc
      _ ≤ ∫t in Ioi (1:ℝ),exp (-t) := by
        apply setIntegral_mono_on hi1 (integrableOn_exp_neg_Ioi 1) measurableSet_Ioi
        intro t ht; have ht1 : 1≤t := le_of_lt ht
        have htp : 0<t := lt_of_lt_of_le zero_lt_one ht1
        unfold logKernel; exact (div_le_self (exp_pos _).le ht1).trans (expProfile_le hb.le htp)
      _ ≤ _ := by rw [integral_exp_neg_Ioi]; norm_num
  have htn (t : ℝ) (ht : t∈Set.uIcc b 1) : t≠0 := by rw [uIcc_of_le hb1] at ht; exact (lt_of_lt_of_le hb ht.1).ne'
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume b 1 :=
    (continuousOn_id.inv₀ htn).intervalIntegrable
  have hmid1 : (∫t in b..1,logKernel b t) ≤ -log b := by
    calc
      _ ≤ ∫t in b..(1:ℝ),t⁻¹ := by
        apply intervalIntegral.integral_mono_on hb1 hbend hinv
        intro t ht; have htp : 0<t := lt_of_lt_of_le hb ht.1
        unfold logKernel; rw [←one_div]; exact div_le_div_of_nonneg_right
          ((expProfile_le hb.le htp).trans (exp_le_one_iff.mpr (neg_nonpos.mpr htp.le))) htp.le
      _ = _ := by rw [integral_inv_of_pos hb zero_lt_one,one_div,log_inv]
  let P := fun t : ℝ => log t-t+b/t
  let Q := fun t : ℝ => t⁻¹-1-b/t^2
  have hPQ (t : ℝ) (ht : t≠0) : HasDerivAt P (Q t) t := by
    apply (((hasDerivAt_log ht).sub (hasDerivAt_id t)).add ((hasDerivAt_const t b).div (hasDerivAt_id t) ht)).congr_deriv
    dsimp [Q];ring
  have hQi : IntervalIntegrable Q volume b 1 := by
    apply ContinuousOn.intervalIntegrable
    have hpow : ContinuousOn (fun t : ℝ => t^2) (Set.uIcc b 1) := (continuous_id.pow 2).continuousOn
    exact (continuousOn_id.inv₀ htn).sub continuousOn_const |>.sub (continuousOn_const.div hpow (fun t ht => pow_ne_zero 2 (htn t ht)))
  have hmid0 : -log b-2 ≤ ∫t in b..1,logKernel b t := by
    calc
      _ ≤ P 1-P b := by dsimp [P];simp [hb.ne'];linarith
      _ = ∫t in b..1,Q t := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hPQ t (htn t ht)) hQi).symm
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hb1 hQi hbend
        intro t ht; have htp := lt_of_lt_of_le hb ht.1
        unfold Q logKernel expProfile
        apply (le_div_iff₀ htp).2
        have H := Real.add_one_le_exp (-t-b/t)
        calc
          _ = (-t-b/t)+1 := by field_simp [htp.ne']; ring
          _ ≤ _ := H
  rw [hsplit]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Single *unsubtracted* mode: at the resonant mass, the coefficient of the
actual radial cutoff logarithm is |k|². In particular no local reference term
has been silently dropped; it is needed before a finite response can exist. -/
theorem resonant_raw_logarithm {ξ : E3} (hξ : ξ≠0) :
    Tendsto (fun z : ℝ => subtractedRadialResponse (5/2) (sourcedField (5/2) (cosineSource ξ) 0) z/log z)
      (𝓝[>] 0) (𝓝 (4*physicalFrequencySq ξ)) := by
  let w := physicalFrequencySq ξ
  have hw : 0<w := mul_pos (sq_pos_of_pos pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have hzsq : Tendsto (fun z : ℝ => w*z^2) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun z : ℝ => w*z^2) := by fun_prop
    have HH := H.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
    simpa only [zero_pow (by decide : 2≠0),mul_zero] using HH
  let R := fun z : ℝ => subtractedRadialResponse (5/2) (sourcedField (5/2) (cosineSource ξ) 0) z
  have hbound : ∀ᶠ z : ℝ in 𝓝[>] 0, |R z-4*w*log z|≤2*w*2+|2*w*log w| := by
    filter_upwards [self_mem_nhdsWithin,hzsq.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with z hz hsmall
    have hp : 0<z := hz
    have hB := L_log_bound (mul_pos hw (sq_pos_of_pos hp)) hsmall.le
    have hlog : log (w*z^2)=log w+2*log z := by rw [log_mul hw.ne' (sq_pos_of_pos hp).ne',log_pow];norm_num
    have H : R z-4*w*log z = (-2*w)*(L (w*z^2)+log (w*z^2))+2*w*log w := by
      rw [hlog]; unfold R; rw [resonant_mode_cutoff_formula hξ hp]; change -2*w*L (w*z^2)-_=_; ring
    rw [H]; apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonpos (show -2*w≤0 by linarith)]
    linarith [mul_le_mul_of_nonneg_left hB (show 0≤2*w by linarith)]
  have hzero : Tendsto (fun z : ℝ => (R z-4*w*log z)/log z) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun z : ℝ => (2*w*2+|2*w*log w|)/|log z|) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero))
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs,abs_div]; exact div_le_div_of_nonneg_right hz (abs_nonneg _)
  have H := hzero.add_const (4*w)
  apply (show Tendsto (fun z : ℝ => (R z-4*w*log z)/log z+4*w) (𝓝[>] 0) (𝓝 (4*w)) by simpa only [zero_add] using H).congr'
  filter_upwards [tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with z hz
  change (R z-4*w*log z)/log z+4*w=R z/log z
  field_simp [(ne_of_lt hz)];ring

/-- Integrability and exact exponential-integral representation of the resonant profile slope. -/
theorem resonant_slope_integral {b : ℝ} (hb : 0<b) :
    IntegrableOn (fun t:ℝ => exp (-t-b/t)/t) (Ioi 0) ∧
    HasDerivAt (modeProfile 1) (-(∫ t:ℝ in Ioi 0, exp (-t-b/t)/t)) b :=
  ⟨kernel_integrable hb,profile_derivative hb⟩

/-- Positive-b differentiability and log divergence of the profile slope,
providing the base for the higher integer mass anomaly tower. -/
theorem resonant_profile_differentiable {b : ℝ} (hb : 0<b) : DifferentiableAt ℝ (modeProfile 1) b :=
  (profile_derivative hb).differentiableAt

theorem resonant_profile_deriv_ratio :
    Tendsto (fun b : ℝ => deriv (modeProfile 1) b/log b) (𝓝[>] 0) (𝓝 1) := by
  have herr : Tendsto (fun b : ℝ => (L b+log b)/log b) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun b : ℝ => 2/|log b|) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_abs_atBot_atTop.comp tendsto_log_nhdsGT_zero))
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with b hb hu
    rw [Real.norm_eq_abs,abs_div]; exact div_le_div_of_nonneg_right (L_log_bound hb hu.le) (abs_nonneg _)
  have H := herr.const_sub (1:ℝ)
  apply (show Tendsto (fun b : ℝ => 1-(L b+log b)/log b) (𝓝[>] 0) (𝓝 1) by simpa only [sub_zero] using H).congr'
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually_lt_atBot 0] with b hb hl
  rw [(profile_derivative hb).deriv];field_simp [(ne_of_lt hl)];ring

#print axioms resonant_profile_deriv_ratio
#print axioms resonant_raw_logarithm
end
end AdS4CFT3.Scalar
