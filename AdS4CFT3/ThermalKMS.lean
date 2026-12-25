import AdS4CFT3.ThermalImaginaryShift
import AdS4CFT3.ThermalTwoPointMatch

/-! Two momentum-resolved Wightman boundary values from the same actual
position correlator on the Rindler cylinder. The boost temperature, spectral
commutator, and its normalization relative to boundary-to-horizon absorption
are conclusions. We do not assume KMS or infer positivity by fiat. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval UpperHalfPlane
noncomputable section

def chartRadius (p:ℝ×ℝ):ℝ:=dist (hPoint p.1 p.2) UpperHalfPlane.I
lemma chartRadius_cont :Continuous chartRadius:=by
  have H:Continuous (fun p:ℝ×ℝ=>hPoint p.1 p.2):=by
    unfold hPoint;apply Continuous.upperHalfPlaneMk;simp only[Complex.mk_eq_add_mul_I];fun_prop
  exact H.dist continuous_const

def spacePref (xi v:ℝ):ℂ:=Complex.ofReal (Real.exp (-v))*testH xi v
def shiftedDensity (d xi ω σ:ℝ)(q:ℝ×ℝ×ℝ):ℂ:=
  spacePref xi q.2.1*(oscillate ω q.1*stripPrimary d (chartRadius q.2) (stripZ q.1 σ))
lemma density_center (d xi ω:ℝ):shiftedDensity d xi ω 0=chartDensity d xi ω:=by
  funext q;unfold shiftedDensity chartDensity cftDensity spacePref;simp only[stripZ,Complex.ofReal_zero,zero_mul,add_zero,center_primary];unfold chartRadius halfKernel;ring

lemma shifted_meas (d xi ω σ:ℝ):Measurable (shiftedDensity d xi ω σ):=by
  have R:Measurable (fun q:ℝ×ℝ×ℝ=>chartRadius q.2):=chartRadius_cont.measurable.comp measurable_snd
  unfold shiftedDensity spacePref testH posPower oscillate stripPrimary stripBlock stripCosh stripZ;fun_prop

lemma density_strip_bound {d σ:ℝ}(hd:0<d)(hσ:|σ|<Real.pi)(xi ω:ℝ)(q:ℝ×ℝ×ℝ):
    ‖shiftedDensity d xi ω σ q‖≤(Real.cos (|σ|/2)^(-d))^2*‖chartDensity d xi ω q‖:=by
  rw[←density_center];unfold shiftedDensity
  simp only[norm_mul];rw[←mul_assoc,←mul_assoc,show stripZ q.1 0=(q.1:ℂ) by simp[stripZ],center_primary,Complex.norm_real,Real.norm_eq_abs]
  have C:0<2*(Real.cosh (chartRadius q.2)+Real.cosh q.1):=by positivity
  rw[abs_of_pos (Real.rpow_pos_of_pos C _)]
  have B:=primary_bound hd (abs_nonneg σ) hσ (le_refl _) (chartRadius q.2) q.1
  rw[←Real.mul_rpow (twocosh_pos _).le (twocosh_pos _).le,cosh_lightcone,add_comm (Real.cosh q.1) (Real.cosh (chartRadius q.2))] at B
  calc _≤_:=mul_le_mul_of_nonneg_left B (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       _=_:=by ring

theorem shifted_integrable {d σ:ℝ}(hd:1/2<d)(hσ:|σ|<Real.pi)(xi ω:ℝ):
    Integrable (shiftedDensity d xi ω σ) (volume.prod (volume.prod volume)):=by
  exact ((chart_integrable hd xi ω).norm.const_mul ((Real.cos (|σ|/2)^(-d))^2)).mono'
    (shifted_meas d xi ω σ).aestronglyMeasurable (Eventually.of_forall (density_strip_bound (by linarith:0<d) hσ xi ω))

def shiftedSpectrum (d xi ω σ:ℝ):ℂ:=∫z:ℝ×ℝ×ℝ,shiftedDensity d xi ω σ z ∂volume.prod (volume.prod volume)
lemma shifted_fubini {d σ:ℝ}(hd:1/2<d)(hσ:|σ|<Real.pi)(xi ω:ℝ):
    shiftedSpectrum d xi ω σ=∫p:ℝ×ℝ,spacePref xi p.1*timeShifted d (chartRadius p) ω σ ∂volume.prod volume:=by
  unfold shiftedSpectrum;rw[integral_prod_symm _ (shifted_integrable hd hσ xi ω)];congr 1;funext p;unfold shiftedDensity timeShifted;dsimp only;rw[integral_const_mul]

/-- Fourier-Helgason spectrum of the genuine position-space cylinder kernel
throughout the open strip. Absolute product integrability justifies the
interchange with its spatial transform. -/
theorem thermal_shifted_spectrum {d σ:ℝ}(hd:1/2<d)(hσ:|σ|<Real.pi)(xi ω:ℝ):
    shiftedSpectrum d xi ω σ=Complex.ofReal (Real.exp (ω*σ))*cftHalfTransform d xi ω:=by
  have Z:shiftedSpectrum d xi ω 0=cftHalfTransform d xi ω:=by unfold shiftedSpectrum;rw[density_center,chart_integral hd]
  rw[←Z,shifted_fubini hd hσ,shifted_fubini hd (by simpa using Real.pi_pos : |(0:ℝ)|<Real.pi),←integral_const_mul]
  apply integral_congr_ae;filter_upwards with p;rw[time_imaginary_shift (by linarith:0<d) hσ];ring

/-- Edge functions are obtained as limits; this definition is not an imposed
Boltzmann ansatz. LimUnder is unique at the nontrivial one-sided filters. -/
def wightmanPlus (d xi ω:ℝ):ℂ:=limUnder (𝓝[<] Real.pi) (shiftedSpectrum d xi ω)
def wightmanMinus (d xi ω:ℝ):ℂ:=limUnder (𝓝[>] (-Real.pi)) (shiftedSpectrum d xi ω)

theorem wightman_edge_limits {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    Tendsto (shiftedSpectrum d xi ω) (𝓝[<] Real.pi) (𝓝 (Complex.ofReal (Real.exp (ω*Real.pi))*cftHalfTransform d xi ω)) ∧
    Tendsto (shiftedSpectrum d xi ω) (𝓝[>] (-Real.pi)) (𝓝 (Complex.ofReal (Real.exp (ω*(-Real.pi)))*cftHalfTransform d xi ω)):=by
  have W:Continuous (fun σ:ℝ=>Complex.ofReal (Real.exp (ω*σ))*cftHalfTransform d xi ω):=by fun_prop
  have L:-Real.pi<Real.pi:=by linarith [Real.pi_pos]
  constructor
  · apply (W.continuousAt (x:=Real.pi)).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [Ioo_mem_nhdsLT L] with σ h;exact (thermal_shifted_spectrum hd (abs_lt.mpr h) xi ω).symm
  · apply (W.continuousAt (x:=-Real.pi)).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [Ioo_mem_nhdsGT L] with σ h;exact (thermal_shifted_spectrum hd (abs_lt.mpr h) xi ω).symm

theorem wightman_values {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    wightmanPlus d xi ω=Complex.ofReal (Real.exp (ω*Real.pi))*cftHalfTransform d xi ω ∧
    wightmanMinus d xi ω=Complex.ofReal (Real.exp (ω*(-Real.pi)))*cftHalfTransform d xi ω:=by
  obtain ⟨A,B⟩:=wightman_edge_limits hd xi ω;exact ⟨A.limUnder_eq,B.limUnder_eq⟩

/-- KMS detailed balance at β=2π in radius-one units, with no KMS hypothesis. -/
theorem thermal_detailed_balance {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    wightmanPlus d xi ω=Complex.ofReal (Real.exp (2*Real.pi*ω))*wightmanMinus d xi ω:=by
  obtain ⟨P,M⟩:=wightman_values hd xi ω;rw[P,M,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add];congr 3;ring

theorem spectral_jump {d:ℝ}(hd:1/2<d)(xi ω:ℝ):
    wightmanPlus d xi ω-wightmanMinus d xi ω=Complex.ofReal (2*Real.sinh (Real.pi*ω))*cftHalfTransform d xi ω:=by
  obtain ⟨P,M⟩:=wightman_values hd xi ω;rw[P,M,←sub_mul,←Complex.ofReal_sub];congr 2;rw[Real.sinh_eq];rw[show ω*(-Real.pi)=-(Real.pi*ω) by ring,mul_comm ω Real.pi];ring

/-- Same edge discontinuity as twice the independently measured horizon
absorption. In the convention chosen this reads 2 Im G_R=ρ for the
physical response G_R=2s B/A. -/
theorem wightman_horizon_identity {s:ℝ}(hs:0<s)(hS:s<1)(xi ω:ℝ):
    bulkPositionNorm s*(wightmanPlus (3/2+s) xi ω-wightmanMinus (3/2+s) xi ω).re=2*(2*s*(green s xi (ω:ℂ)).im):=by
  rw[spectral_jump (by linarith:1/2<3/2+s),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,thermal_holographic_match hs hS];ring

#print axioms thermal_shifted_spectrum
#print axioms thermal_detailed_balance
#print axioms wightman_horizon_identity
end
end AdS4CFT3.Scalar.Thermal
