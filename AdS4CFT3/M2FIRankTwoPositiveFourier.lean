import AdS4CFT3.M2FIRankTwoSechModes
/-! # A positive spectral convolution for the FI normalization
Although the Cartan FI factor is a phase, the Fourier transform of
the square of the one-particle Boltzmann kernel is strictly positive
at every real frequency. Here we derive that fact from the original
sech inverse and forward transforms; no analytic continuation in ζ,
Gamma-function zero statement or assumption of positivity is needed. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology
def thermalSquare (s:ℝ):ℝ:=boltz s^2
def positiveSpectral (p u:ℝ):ℝ:=fourierWeight u*(π/cosh (π*(p+u)))

theorem boltz_positive (s:ℝ):0<boltz s:=by unfold boltz;positivity
theorem boltz_continuous:Continuous boltz:=by
  unfold boltz;fun_prop (disch:=intros;positivity)
theorem thermal_at_most_one (t:ℝ):boltz t≤1:=by
  rw [boltz,inv_le_one₀ (by positivity)]
  linarith [one_le_cosh (t/2)]
theorem thermal_integrable:Integrable thermalSquare:=by
  apply boltz_integrable.mono' (boltz_continuous.pow 2).aestronglyMeasurable
  apply Eventually.of_forall;intro s
  change ‖boltz s^2‖≤boltz s
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (thermal_at_most_one s) (boltz_positive s).le

theorem spectral_positive (p t:ℝ):0<positiveSpectral p t:=
  mul_pos (boltz_positive _) (div_pos pi_pos (cosh_pos _))
theorem spectral_continuous (p:ℝ):Continuous (positiveSpectral p):=by
  unfold positiveSpectral fourierWeight
  exact (boltz_continuous.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.div (continuous_cosh.comp (continuous_const.mul (continuous_const.add continuous_id)))
      (fun _=>(cosh_pos _).ne'))

theorem spectral_integrable (p:ℝ):Integrable (positiveSpectral p):=by
  apply (fourierWeight_integrable.mul_const π).mono' (spectral_continuous p).aestronglyMeasurable
  apply Eventually.of_forall;intro t
  rw [Real.norm_eq_abs,abs_of_pos (spectral_positive p t)]
  exact mul_le_mul_of_nonneg_left (div_le_self pi_pos.le (one_le_cosh _)) (boltz_positive _).le

theorem spectral_convolution (p:ℝ):fourier thermalSquare p=((∫u:ℝ,positiveSpectral p u:ℝ):ℂ):=by
  let f (s u:ℝ):ℂ:=(boltz s:ℂ)*char p s*((fourierWeight u:ℂ)*char s u)
  have cW:Continuous fourierWeight:=boltz_continuous.comp (continuous_const.mul continuous_id)
  have cf:Continuous (Function.uncurry f):=by
    unfold f Function.uncurry
    exact ((Complex.continuous_ofReal.comp (boltz_continuous.comp continuous_fst)).mul
      (char_cont.comp (continuous_const.prodMk continuous_fst))).mul
      ((Complex.continuous_ofReal.comp (cW.comp continuous_snd)).mul char_cont)
  have hi:Integrable (Function.uncurry f) (volume.prod volume):=by
    apply (boltz_integrable.mul_prod fourierWeight_integrable).mono' cf.aestronglyMeasurable
    apply Eventually.of_forall;rintro ⟨s,u⟩
    simp [f,Function.uncurry,char_norm,Real.norm_eq_abs,abs_of_pos (boltz_positive s),
      abs_of_pos (boltz_positive ((2*π)*u)),fourierWeight]
  have start(s:ℝ): (∫u:ℝ,f s u)=char p s*(thermalSquare s:ℂ):=by
    unfold f;rw [integral_const_mul,sech_inverse];unfold thermalSquare;push_cast;ring
  have changePhase(s u:ℝ):char p s*char s u=char (p+u) s:=by
    unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
  have swap(s u:ℝ):f s u=(fourierWeight u:ℂ)*((boltz s:ℂ)*char (p+u) s):=by
    unfold f;rw [←changePhase];ring
  have last(u:ℝ):(∫s:ℝ,f s u)=(positiveSpectral p u:ℂ):=by
    simp_rw [swap,integral_const_mul,sech_transform]
    unfold positiveSpectral;push_cast;rfl
  unfold fourier;simp_rw [←start];rw [integral_integral_swap hi]
  simp_rw [last,integral_complex_ofReal]

theorem thermal_frequency_positive (p:ℝ):0<(fourier thermalSquare p).re:=by
  rw [spectral_convolution,Complex.ofReal_re]
  exact integral_pos_of_integrable_nonneg_ne_zero (spectral_continuous p) (spectral_integrable p)
    (fun s=>(spectral_positive p s).le) (spectral_positive p 0).ne'

theorem no_FI_zero_from_logistic (p:ℝ):fourier thermalSquare p≠0:=by
  intro e;have h:=thermal_frequency_positive p;rw [e] at h;exact lt_irrefl _ h

#print axioms spectral_convolution
#print axioms thermal_frequency_positive
end AdS4CFT3.M2FIRankTwo
