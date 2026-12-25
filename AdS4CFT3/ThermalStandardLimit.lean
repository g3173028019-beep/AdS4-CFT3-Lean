import AdS4CFT3.ThermalStandardRadial

/-! Retarded Δ=2 thermal two-point function obtained by explicitly regulating
and subtracting its actual position-space CFT discontinuity in H² polar
coordinates, with no dispersion ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def standardStripTransform (xi:ℝ)(ω:ℂ)(σ:ℝ):ℂ:=
  (2*(Real.pi:ℂ))*(∫t in Ioi (0:ℝ),boostPhase ω t*(∫h in Ioi (1:ℝ),stdTest xi h*radialJump 2 t σ h))
lemma std_norm : signedPositionNorm (1/2)=1/Real.pi^2:=by
  have P:Real.pi^(3/2:ℝ)=Real.pi*Real.sqrt Real.pi:=by rw[Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one]
  have G:Real.Gamma 2=1:=by simpa using Real.Gamma_nat_eq_factorial 1
  rw[signedPositionNorm,show (3/2:ℝ)+1/2=2 by norm_num,G,P,Real.Gamma_one_half_eq]
  field_simp[Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne'];nlinarith [Real.sq_sqrt Real.pi_pos.le]
lemma finite_slope_time {ω:ℂ}(hω:0≤ω.im)(xi:ℝ){σ:ℝ}(hσ:σ∈Ioo 0 Real.pi)(hc:Real.cos σ< -(1/2:ℝ)):
    IntegrableOn (fun t=>boostPhase ω t*slopeProj xi σ t) (Ioi 0):=by
  have M:= (continuous_iff_continuousAt.mpr fun t=>(boost_deriv ω t).continuousAt).measurable.mul (slopeProj_meas xi σ)
  apply ((integrableOn_exp_mul_Ioi (show -(1/2:ℝ)<0 by norm_num) 0).const_mul (slopeConst xi*(2*Real.pi))).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t H
  have T:0<t:=H;change ‖boostPhase ω t*slopeProj xi σ t‖≤_;rw[norm_mul];apply (mul_le_of_le_one_left (norm_nonneg _) (boost_norm hω T.le)).trans
  apply (slopeProj_bound xi T hσ).trans;rw[mul_assoc,show -(1/2:ℝ)*t= -t/2 by ring];exact mul_le_mul_of_nonneg_left (cone_profile_decay T hσ hc) (slopeConst_nonneg _)
lemma finite_standard_split {ω:ℂ}(hω:0≤ω.im)(xi:ℝ){σ:ℝ}(hσ:σ∈Ioo 0 Real.pi)(hc:Real.cos σ< -(1/2:ℝ)):
    standardStripTransform xi ω σ=(Real.pi:ℂ)*((∫t in Ioi (0:ℝ),boostPhase ω t*Complex.ofReal (tipOrigin σ t))+(∫t in Ioi (0:ℝ),boostPhase ω t*slopeProj xi σ t)):=by
  have A:=boosted_tip_int hσ hω (g:=tipOrigin σ) (by unfold tipOrigin cauchyWindow coneCenter coneWidth;fun_prop) (tip_origin_mass hσ).1
  have B:=finite_slope_time hω xi hσ hc
  have E(t:ℝ)(H:0<t):2*(boostPhase ω t*(∫h in Ioi (1:ℝ),stdTest xi h*radialJump 2 t σ h))=boostPhase ω t*Complex.ofReal (tipOrigin σ t)+boostPhase ω t*slopeProj xi σ t:=by
    linear_combination (boostPhase ω t)*spectral_radial_ibp xi H hσ
  have U:=setIntegral_congr_fun (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun t H=>E t H)
  rw[integral_const_mul,integral_add A B] at U
  unfold standardStripTransform;linear_combination (Real.pi:ℂ)*U

/-- Actual regulated real-time radial spacetime transform, including the
origin at h=1. The counterterm is fixed in the specified strip scheme. -/
theorem standard_retarded_from_strip {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>Complex.ofReal (signedPositionNorm (1/2))*(standardStripTransform xi ω σ-(Real.pi:ℂ)*(Real.tan (σ/2):ℂ))) (𝓝[<] Real.pi) (𝓝 (green (1/2) xi ω)):=by
  have V:=((renormalized_tip hω).add (integrated_slope hω xi)).const_mul ((Real.pi:ℂ)⁻¹)
  have P:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have E:(Real.pi:ℂ)⁻¹*(I*ω*(Real.pi:ℂ)+(Real.pi:ℂ)*(∫t in Ioi (0:ℝ),boostPhase ω t*sphericalK xi t))=green (1/2) xi ω:=by rw[←standard_response hω xi];field_simp[P]
  rw[E] at V;apply V.congr'
  have C:∀ᶠ σ in 𝓝[<] Real.pi,Real.cos σ< -(1/2:ℝ):=(Real.continuous_cos.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=Real.pi) (s:=Iio Real.pi))).eventually_lt_const (by rw[Real.cos_pi];norm_num)
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos,C] with σ hσ hc
  rw[finite_standard_split hω xi hσ hc,std_norm];push_cast;field_simp[P] <;> ring

#print axioms standard_retarded_from_strip
end
end AdS4CFT3.Scalar.Thermal
