import AdS4CFT3.ThermalBFPacketDephase

/-! Sharp post-pulse norm asymptotics for genuinely distributed, possibly
nonseparable data. The time-L¹ envelope need only be square integrable in
the spectral measure; no compact band, separability, or common amplitude
bound is used in this spectral theorem. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section

structure BFSpectralHistory (S:Set ℝ)(w:ℝ→ℝ)(F:ℝ→ℝ→ℂ):Prop where
  joint : Measurable (fun p:ℝ×ℝ=>F p.1 p.2)
  fibre : ∀k∈S,IntegrableOn (F k) (Ici 0)
  energy : IntegrableOn (fun k=>w k*bfHistoryMass (F k)^2) S
def bfPositiveRay (F:ℝ→ℝ→ℂ)(k:ℝ):ℂ:=bfHistoryMode 0 k (F k)
def bfNegativeRay (F:ℝ→ℝ→ℂ)(k:ℝ):ℂ:=bfHistoryMode 0 (-k) (F k)
def bfPostSpectrum (F:ℝ→ℝ→ℂ)(t k:ℝ):ℂ:=bfAfter k (F k) t
def bfScaledSpectrum (F:ℝ→ℝ→ℂ)(t k:ℝ):ℂ:=(Real.exp t:ℂ)*bfAfter k (F k) t
lemma bfLead_rays (F:ℝ→ℝ→ℂ)(k t:ℝ):bfLead k (F k) t=bfRays (bfPositiveRay F) (bfNegativeRay F) t k:=by simp [bfLead,bfRays,bfPositiveRay,bfNegativeRay,bfUnit,neg_mul]
lemma bf_scale_energy (S:Set ℝ)(w:ℝ→ℝ)(F:ℝ→ℝ→ℂ)(t:ℝ):
    bfWeightEnergy S w (bfScaledSpectrum F t)=Real.exp (2*t)*bfWeightEnergy S w (bfPostSpectrum F t):=by
  unfold bfWeightEnergy bfScaledSpectrum bfPostSpectrum;rw[←integral_const_mul];apply integral_congr_ae;filter_upwards with k
  rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,show Real.exp (2*t)=Real.exp t^2 by rw[two_mul,Real.exp_add,pow_two]];ring
lemma bf_sq_int_of_bound {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){F:ℝ→ℝ→ℂ}(H:BFSpectralHistory S w F)
    {f:ℝ→ℂ}(M:Measurable f)(c:ℝ)(B:∀k∈S,‖f k‖≤c*bfHistoryMass (F k)):IntegrableOn (fun k=>w k*‖f k‖^2) S:=by
  apply (H.energy.const_mul (c^2)).mono' (W.mul (M.norm.pow_const 2)).aestronglyMeasurable
  filter_upwards[ae_restrict_mem (μ:=volume) MS] with k K
  rw[Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (P k K) (sq_nonneg _))]
  calc
    _≤w k*(c*bfHistoryMass (F k))^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (B k K) 2) (P k K)
    _=_:=by ring
lemma bf_norm_square_comparison {a b:ℂ}{D m:ℝ}(R:‖a-b‖≤D*m)(B:‖b‖≤2*m):
    |‖a‖^2-‖b‖^2|≤(D*(D+4))*m^2:=by
  have U:‖a‖≤‖a-b‖+‖b‖:=by calc
    _=‖a-b+b‖:=by rw[sub_add_cancel]
    _≤_:=norm_add_le _ _
  rw[show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _≤(D*m)*(D*m+4*m):=mul_le_mul ((abs_norm_sub_norm_le a b).trans R) (by linarith) (by positivity) ((norm_nonneg _).trans R)
    _=_:=by ring
lemma bfRemScale_nonneg {t:ℝ}(T:0<t):0≤bfRemScale t:=by rw[bfRemScale_eq T];positivity [Real.sinh_pos_iff.mpr T]
def bfTruncEnergyScale (t:ℝ):ℝ:=bfRemScale t*(bfRemScale t+4)
lemma bfTruncEnergyScale_zero:Tendsto bfTruncEnergyScale atTop (𝓝 0):=by
  unfold bfTruncEnergyScale;simpa [Pi.mul_def] using bfRemScale_zero.mul (bfRemScale_zero.add_const 4)
theorem spectral_pulse_error {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){F:ℝ→ℝ→ℂ}(H:BFSpectralHistory S w F){t:ℝ}(T:0<t):
    |bfWeightEnergy S w (bfScaledSpectrum F t)-bfWeightEnergy S w (bfRays (bfPositiveRay F) (bfNegativeRay F) t)|≤bfTruncEnergyScale t*(∫k in S,w k*bfHistoryMass (F k)^2):=by
  have I:IntegrableOn (fun k=>w k*‖bfScaledSpectrum F t k‖^2) S:=by
    apply bf_sq_int_of_bound MS W P H (measurable_const.mul (bfAfter_meas H.joint t)) (Real.exp t*(1/Real.sinh t))
    intro k K;change ‖(Real.exp t:ℂ)*bfAfter k (F k) t‖≤(Real.exp t*(1/Real.sinh t))*bfHistoryMass (F k);rw[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_assoc];exact mul_le_mul_of_nonneg_left (bfAfter_norm (H.fibre k K) k T) (Real.exp_pos _).le
  have L:IntegrableOn (fun k=>w k*‖bfRays (bfPositiveRay F) (bfNegativeRay F) t k‖^2) S:=by
    simp_rw[←bfLead_rays];exact bf_sq_int_of_bound MS W P H (bfLead_band_meas H.joint t) 2 (fun k K=>bfLead_norm (H.fibre k K) k t)
  rw[bfWeightEnergy,bfWeightEnergy,←integral_sub I L,←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le (H.energy.const_mul (bfTruncEnergyScale t));filter_upwards[ae_restrict_mem (μ:=volume) MS] with k K
  rw[Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (P k K),←bfLead_rays]
  calc
    _≤w k*((bfRemScale t*(bfRemScale t+4))*bfHistoryMass (F k)^2):=mul_le_mul_of_nonneg_left (bf_norm_square_comparison (leading_ringdown_error (H.fibre k K) k T) (bfLead_norm (H.fibre k K) k t)) (P k K)
    _=_:=by unfold bfTruncEnergyScale;ring
/-- The diagonal is an exact limit of the full measured causal evolution,
not just a long-time average or an asymptotic for individual modes. -/
theorem postpulse_energy_dephasing {S:Set ℝ}(MS:MeasurableSet S){w:ℝ→ℝ}(W:Measurable w)(P:∀k∈S,0≤w k){F:ℝ→ℝ→ℂ}(H:BFSpectralHistory S w F):
    Tendsto (fun t:ℝ=>Real.exp (2*t)*bfWeightEnergy S w (bfPostSpectrum F t)) atTop
      (𝓝 (bfWeightEnergy S w (bfPositiveRay F)+bfWeightEnergy S w (bfNegativeRay F))):=by
  have A:Measurable (bfPositiveRay F):=bfMoment_meas H.joint 0 (q:=id) measurable_id
  have B:Measurable (bfNegativeRay F):=bfMoment_meas H.joint 0 (q:=fun k:ℝ=>-k) measurable_id.neg
  have IA:=bf_sq_int_of_bound MS W P H A 1 (fun k K=>by simpa [bfPositiveRay] using bf_history_mode_bound (H.fibre k K) 0 k)
  have IB:=bf_sq_int_of_bound MS W P H B 1 (fun k K=>by simpa [bfNegativeRay] using bf_history_mode_bound (H.fibre k K) 0 (-k))
  have L:=finite_energy_dephasing MS W P A B IA IB
  let a:=fun t=>bfWeightEnergy S w (bfScaledSpectrum F t)
  let b:=fun t=>bfWeightEnergy S w (bfRays (bfPositiveRay F) (bfNegativeRay F) t)
  have Z:Tendsto (fun t=>a t-b t) atTop (𝓝 0):=by
    apply squeeze_zero_norm';filter_upwards[eventually_gt_atTop (0:ℝ)] with t T;exact spectral_pulse_error MS W P H T
    simpa using bfTruncEnergyScale_zero.mul_const (∫k in S,w k*bfHistoryMass (F k)^2)
  have J:=Z.add L
  simpa only[Pi.add_def,a,b,sub_add_cancel,zero_add,bf_scale_energy] using J
#print axioms postpulse_energy_dephasing
end
end AdS4CFT3.Scalar.Thermal
