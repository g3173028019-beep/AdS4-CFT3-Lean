import AdS4CFT3.RieszFourier
import AdS4CFT3.ScalarCanonical
import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Evaluation of the compensated Mellin integral in 0<s<1 by an absolutely
convergent positive Schwinger double integral (no analytic continuation). -/
namespace AdS4CFT3.Scalar
open MeasureTheory Set Real Filter
noncomputable section

theorem compensated_mellin {s a : ℝ} (hs : 0<s) (hs' : s<1) (ha : 0≤a) :
    (∫ u : ℝ in Ioi 0, u^(-s-1)*(1-exp (-a*u))) = Gamma (1-s)*a^s/s := by
  by_cases ha0 : a=0
  · simp [ha0, Real.zero_rpow hs.ne']
  have hp : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
  let μ : Measure ℝ := volume.restrict (Ioo 0 a)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let L (r u : ℝ) := u^(-s)*exp (-r*u)
  have hinner (r : ℝ) (hr : 0<r) : (∫ u, L r u ∂ν) = Gamma (1-s)*r^(s-1) := by
    have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1-s) (by linarith) hr
    rw [show 1-s-1 = -s by ring] at H
    change (∫ u : ℝ in Ioi 0, u^(-s)*exp (-r*u)) = _
    simp_rw [neg_mul]
    rw [H, one_div, ←Real.rpow_neg_eq_inv_rpow, show -(1-s)=s-1 by ring, mul_comm]
  have hout : (∫ r, r^(s-1) ∂μ)=a^s/s := by
    change (∫ r : ℝ in Ioo 0 a, r^(s-1))=_
    rw [←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le ha,
      integral_rpow (Or.inl (show -1<s-1 by linarith)), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  have hmeas : AEStronglyMeasurable (Function.uncurry L) (μ.prod ν) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun p : ℝ×ℝ => p.2^(-s)*exp (-p.1*p.2)); fun_prop
  have hprod : Integrable (Function.uncurry L) (μ.prod ν) := by
    apply (integrable_prod_iff hmeas).2
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=a))] with r hr
      apply Integrable.of_integral_ne_zero
      change (∫ u, L r u ∂ν) ≠ 0
      rw [hinner r hr.1]
      exact (mul_pos (Gamma_pos_of_pos (by linarith)) (rpow_pos_of_pos hr.1 _)).ne'
    · have hr : Integrable (fun r : ℝ => r^(s-1)) μ := Integrable.of_integral_ne_zero (hout ▸ (div_pos (rpow_pos_of_pos hp _) hs).ne')
      apply (hr.const_mul (Gamma (1-s))).congr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=a))] with r hr
      change Gamma (1-s)*r^(s-1) = ∫ u, ‖L r u‖ ∂ν
      rw [←hinner r hr.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
      exact (Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hu) _) (exp_pos _).le)).symm
  have hswitch (u : ℝ) (hu : 0<u) : (∫ r, L r u ∂μ)=u^(-s-1)*(1-exp (-a*u)) := by
    have hant (r : ℝ) : HasDerivAt (fun y : ℝ => exp (-y*u)/(-u)) (exp (-r*u)) r := by
      apply (((hasDerivAt_id r).neg.mul_const u).exp.div_const (-u)).congr_deriv
      simp only [Pi.neg_apply, id_eq]; field_simp
    change (∫ r : ℝ in Ioo 0 a, u^(-s)*exp (-r*u)) = _
    rw [integral_const_mul, ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hant r)
        (show IntervalIntegrable (fun r:ℝ => exp (-r*u)) volume 0 a from
          (Real.continuous_exp.comp (continuous_id.neg.mul_const u)).intervalIntegrable 0 a),
      Real.rpow_sub hu (-s) 1, Real.rpow_one]; simp; ring
  calc
    _ = ∫ u, ∫ r, L r u ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu using (hswitch u hu).symm
    _ = ∫ r, ∫ u, L r u ∂ν ∂μ := (integral_integral_swap hprod).symm
    _ = ∫ r, Gamma (1-s)*r^(s-1) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=a))] with r hr using hinner r hr.1
    _ = _ := by rw [integral_const_mul, hout]; ring

/-- Reciprocal Schwinger variable, the form needed by the Gaussian transform. -/
theorem compensated_mellin_reciprocal {s a : ℝ} (hs : 0<s) (hs' : s<1) (ha : 0≤a) :
    (∫ t : ℝ in Ioi 0, t^(s-1)*(1-exp (-a/t))) = Gamma (1-s)*a^s/s := by
  rw [←compensated_mellin hs hs' ha, ←integral_comp_rpow_Ioi
    (fun u : ℝ => u^(-s-1)*(1-exp (-a*u))) (p := (-1:ℝ)) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht; dsimp only
  rw [abs_neg,abs_one,one_mul,smul_eq_mul, ←Real.rpow_mul ht.le, ←mul_assoc,
     ←Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
  congr 2; ring


open AdS4CFT3.CFT CFT.Riesz
open scoped RealInnerProductSpace FourierTransform Topology
/-- Real Fourier mode; frequency ξ is in mathlib's cycles convention,
so its physical wave number has length 2π‖ξ‖. -/
def cosineSource (ξ x : E3) : ℝ := cos (2*π*⟪x,ξ⟫)

private theorem cosine_C2 (ξ : E3) : ContDiff ℝ 2 (cosineSource ξ) := by
  have h : ContDiff ℝ 2 (fun v : E3 => ⟪v,ξ⟫) := by
    exact contDiff_id.inner ℝ contDiff_const
  unfold cosineSource
  exact Real.contDiff_cos.comp (contDiff_const.mul h)
private theorem cosine_bound (ξ x : E3) : |cosineSource ξ x|≤1 := abs_le.mpr ⟨neg_one_le_cos _, cos_le_one _⟩

theorem cosine_symmetric (ξ x v : E3) :
    symmetricIncrement (cosineSource ξ) x v = -2*cosineSource ξ x*(1-cosineSource ξ v) := by
  unfold symmetricIncrement cosineSource
  rw [inner_add_left,inner_sub_left,mul_add,mul_sub,Real.cos_add,Real.cos_sub]; ring

theorem mass_heat {t : ℝ} (ht : 0<t) : (∫ v : E3, heat t v)=t^(-(3/2 : ℝ)) := by
  have htv (v : E3) : heat t v=exp (-(π*t)*‖v‖^2) := by unfold heat; congr 1; ring
  simp_rw [htv]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos pi_pos ht), show Module.finrank ℝ E3=3 by simp [E3],
    show π/(π*t)=t⁻¹ by field_simp [pi_pos.ne'], Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  norm_num

theorem heat_cos {t : ℝ} (ht : 0<t) (ξ : E3) :
    (∫ v : E3, heat t v*cosineSource ξ v)=t^(-(3/2 : ℝ))*heat t⁻¹ ξ := by
  let E (v : E3) := Complex.exp (((-2*π*⟪v,ξ⟫:ℝ):ℂ)*Complex.I)*(heat t v:ℂ)
  have hreal (v : E3) : RCLike.re (E v)=heat t v*cosineSource ξ v := by
    change (Complex.exp (((-2*π*⟪v,ξ⟫:ℝ):ℂ)*Complex.I)*(heat t v:ℂ)).re=_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
    unfold cosineSource; rw [neg_mul,neg_mul,cos_neg,mul_comm]
  have hn : Integrable (heat t) := Integrable.of_integral_ne_zero ((mass_heat ht) ▸ (rpow_pos_of_pos ht _).ne')
  have hE : Integrable E := by
    apply hn.mono' ?_ (Eventually.of_forall (fun v => ?_))
    · apply Measurable.aestronglyMeasurable; unfold E heat; fun_prop
    · change ‖Complex.exp (((-2*π*⟪v,ξ⟫:ℝ):ℂ)*Complex.I)*(heat t v:ℂ)‖≤heat t v
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (heat_nonneg _ _)]
  have heq : (∫ v, E v)=𝓕 (fun y : E3 => (heat t y:ℂ)) ξ := by rw [Real.fourier_eq']; rfl
  simp_rw [←hreal]
  rw [integral_re hE, heq, heat_fourier ht, Complex.real_smul]
  simp

private theorem heat_compensated {t : ℝ} (ht : 0<t) (ξ : E3) :
    (∫ v : E3, heat t v*(1-cosineSource ξ v))=t^(-(3/2:ℝ))*(1-exp (-(π*‖ξ‖^2)/t)) := by
  have hn : Integrable (heat t) := Integrable.of_integral_ne_zero ((mass_heat ht) ▸ (rpow_pos_of_pos ht _).ne')
  have hc : Integrable (fun v : E3 => heat t v*cosineSource ξ v) := hn.mul_bdd
    (cosine_C2 ξ).continuous.aestronglyMeasurable (Eventually.of_forall (cosine_bound ξ))
  simp_rw [mul_sub,mul_one]; rw [integral_sub hn hc, mass_heat ht, heat_cos ht]
  unfold heat; rw [div_eq_mul_inv (-(π*‖ξ‖^2)), neg_mul]

theorem oscillation_integrable {d : ℝ} (hd : 3/2<d) (hd' : d<5/2) (ξ : E3) :
    Integrable (fun v : E3 => power d v*(1-cosineSource ξ v)) := by
  obtain ⟨C,hC⟩ := quadratic_increment_of_C2 (cosine_C2 ξ) 0
  have h := fractionalDensity_integrable hd hd' 0 (cosine_C2 ξ).continuous (cosine_bound ξ) hC
  apply (h.const_mul (-1/2 : ℝ)).congr
  refine Eventually.of_forall (fun v => ?_)
  change (-1/2 : ℝ)*fractionalDensity d 0 (cosineSource ξ) 0 v = _
  rw [fractionalDensity, cosine_symmetric, show cosineSource ξ 0 = 1 by simp [cosineSource]]
  unfold power; simp only [zero_pow (by decide : 2≠0), add_zero]
  rw [←Real.rpow_natCast ‖v‖ 2, ←Real.rpow_mul (norm_nonneg _)]; push_cast; rw [show (2:ℝ)*(-d)=-(2*d) by ring]; ring

/-- A genuinely absolutely integrable joint representation; the subtraction
at frequency zero is inside the integrand before Fubini. -/
private theorem joint_osc {d : ℝ} (hd : 3/2<d) (hd' : d<5/2) (ξ : E3) :
    Integrable (fun p : E3×ℝ => weight d p.2 p.1*(1-cosineSource ξ p.1))
      ((volume : Measure E3).prod (volume.restrict (Ioi 0))) := by
  have hdp : 0<d := by linarith
  have hmeas : Measurable (fun p : E3×ℝ => weight d p.2 p.1*(1-cosineSource ξ p.1)) := by
    unfold weight heat cosineSource; fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
  constructor
  · filter_upwards [volume.ae_ne (0:E3)] with v hv using (integrable_weight hdp hv).mul_const _
  · apply ((oscillation_integrable hd hd' ξ).const_mul (mellinFactor d)).congr
    filter_upwards [volume.ae_ne (0:E3)] with v hv
    change mellinFactor d*(power d v*(1-cosineSource ξ v))=∫ t in Ioi 0, ‖weight d t v * (1-cosineSource ξ v)‖
    rw [←mul_assoc,←mellin_heat hdp hv,←integral_mul_const]; apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (Real.norm_of_nonneg (mul_nonneg (weight_nonneg d ht v) (sub_nonneg.mpr (cos_le_one _)))).symm

private theorem cosine_mellin {s : ℝ} (hs : 0<s) (hs' : s<1) (ξ : E3) :
    mellinFactor (3/2+s)*(∫ v : E3, power (3/2+s) v*(1-cosineSource ξ v)) =
      Gamma (1-s)*(π*‖ξ‖^2)^s/s := by
  let d := 3/2+s
  have hd : 3/2<d := by dsimp [d]; linarith
  have hd' : d<5/2 := by dsimp [d]; linarith
  have hdp : 0<d := by linarith
  calc
    _ = ∫ v : E3, ∫ t in Ioi 0, weight d t v*(1-cosineSource ξ v) := by
      rw [←integral_const_mul]; apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:E3)] with v hv
      rw [integral_mul_const,mellin_heat hdp hv]; ring
    _ = ∫ t in Ioi 0, ∫ v : E3, weight d t v*(1-cosineSource ξ v) := integral_integral_swap (joint_osc hd hd' ξ)
    _ = ∫ t in Ioi 0, t^(s-1)*(1-exp (-(π*‖ξ‖^2)/t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp_rw [weight, mul_assoc]
      rw [integral_const_mul, heat_compensated ht, ←mul_assoc, ←rpow_add ht, show d-1+ -(3/2:ℝ)=s-1 by dsimp [d]; ring]
    _ = _ := compensated_mellin_reciprocal hs hs' (by positivity)

/-- Exact signed frequency response (cycles convention); its physical
homogeneity is 2s where Δ=3/2+s. -/
def spectralResponse (s : ℝ) (ξ : E3) : ℝ :=
  -(Gamma (1-s)/(s*Gamma s))*(π^2*‖ξ‖^2)^s

theorem normalized_cosine_moment {s : ℝ} (hs : 0<s) (hs' : s<1) (ξ : E3) :
    (∫ v : E3, power (3/2+s) v*(1-cosineSource ξ v))/kernelMass (3/2+s) = -spectralResponse s ξ := by
  let d := 3/2+s
  have hd : 3/2<d := by dsimp [d]; linarith
  have hd0 : 0<d := by linarith
  have hgs := (Gamma_pos_of_pos hs).ne'
  have hgd := (Gamma_pos_of_pos hd0).ne'
  have hM := (kernelMass_pos hd).ne'
  have hN : mellinFactor d ≠ 0 := (mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos hd0)).ne'
  have hconst : mellinFactor d*kernelMass d = π^(-s)*Gamma s := by
    unfold mellinFactor
    rw [kernelMass_gamma hd, show d-3/2=s by dsimp [d]; ring]
    have hp : π^(-d)*π^(3/2 : ℝ)=π^(-s) := by rw [←rpow_add pi_pos]; congr 1; dsimp [d]; ring
    rw [←hp]; field_simp
  have hscale : (π*‖ξ‖^2)^s = π^(-s)*(π^2*‖ξ‖^2)^s := by
    calc
      _ = π^(-s)*(π^s*(π*‖ξ‖^2)^s) := by rw [←mul_assoc, ←Real.rpow_add pi_pos]; simp
      _ = _ := by rw [←Real.mul_rpow pi_pos.le (show 0≤π*‖ξ‖^2 by positivity), show π*(π*‖ξ‖^2)=π^2*‖ξ‖^2 by ring]
  change (∫ v : E3, power d v*(1-cosineSource ξ v))/kernelMass d = -spectralResponse s ξ
  calc
    _ = (mellinFactor d*(∫ v : E3, power d v*(1-cosineSource ξ v)))/(mellinFactor d*kernelMass d) := by field_simp
    _ = _ := by rw [cosine_mellin hs hs' ξ,hconst,hscale]; unfold spectralResponse; field_simp [(rpow_pos_of_pos pi_pos (-s)).ne']

private theorem normalized_density_cosine {s : ℝ} (hs : 0<s) (hs' : s<1) (ξ x : E3) :
    (1/(2*kernelMass (3/2+s))) * (∫ v : E3, fractionalDensity (3/2+s) 0 (cosineSource ξ) x v) =
    spectralResponse s ξ*cosineSource ξ x := by
  let d := 3/2+s
  have hform (v : E3) : fractionalDensity d 0 (cosineSource ξ) x v =
      (-2*cosineSource ξ x)*(power d v*(1-cosineSource ξ v)) := by
    rw [fractionalDensity,cosine_symmetric]; unfold power
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [←Real.rpow_natCast ‖v‖ 2, ←Real.rpow_mul (norm_nonneg _)]; push_cast
    rw [show (2:ℝ)*(-d)=-(2*d) by ring]; ring
  change (1/(2*kernelMass d))*(∫ v : E3, fractionalDensity d 0 (cosineSource ξ) x v)=_
  simp_rw [hform]; rw [integral_const_mul]
  have H := normalized_cosine_moment hs hs' ξ
  change (∫ v : E3, power d v*(1-cosineSource ξ v))/kernelMass d= -spectralResponse s ξ at H
  calc
    _ = -((∫ v : E3, power d v*(1-cosineSource ξ v))/kernelMass d)*cosineSource ξ x := by ring
    _ = _ := by rw [H,neg_neg]

/-- The finite-part position kernel and the bulk subtracted momentum have the
same explicitly computed spectral action on each bounded plane wave, including
the zero mode. There is no truncated Fourier expansion hypothesis. -/
theorem canonical_cosine_spectral {s : ℝ} (hs : 0<s) (hs' : s<1) (ξ x : E3) :
    Tendsto (subtractedRadialResponse (3/2+s) (sourcedField (3/2+s) (cosineSource ξ) x))
      (𝓝[>] 0) (𝓝 ((2*s)*spectralResponse s ξ*cosineSource ξ x)) := by
  have H := canonical_fractional_response (d:=3/2+s) (by linarith) (by linarith) x (cosine_C2 ξ) (cosine_bound ξ)
  rw [show 2*(3/2+s)-3=2*s by ring, show 2*s/(2*kernelMass (3/2+s))=(2*s)*(1/(2*kernelMass (3/2+s))) by ring,
    mul_assoc, normalized_density_cosine hs hs', ←mul_assoc] at H
  exact H

/-- m²L²=−2: the actual renormalized inward normal derivative acts on a mode
of physical wave-vector k=2πξ by −‖k‖, in exact agreement with the regular
radial ODE, now derived again from the absolute real-space singular integral. -/
theorem conformal_cosine_spectral (ξ x : E3) :
    Tendsto (subtractedRadialResponse 2 (sourcedField 2 (cosineSource ξ) x)) (𝓝[>] 0)
      (𝓝 (-(2*π*‖ξ‖)*cosineSource ξ x)) := by
  have hr : (π^2*‖ξ‖^2)^(1/2:ℝ)=π*‖ξ‖ := by
    rw [←mul_pow,←Real.sqrt_eq_rpow,Real.sqrt_sq (mul_nonneg pi_pos.le (norm_nonneg _))]
  have hsp : spectralResponse (1/2) ξ = -(2*π*‖ξ‖) := by
    unfold spectralResponse
    rw [show 1-(1/2:ℝ)=1/2 by norm_num, hr]
    field_simp [(Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)).ne']
  have H := canonical_cosine_spectral (s:=1/2) (by norm_num) (by norm_num) ξ x
  rw [hsp, show 3/(2:ℝ)+1/2=2 by norm_num, show 2*(1/2:ℝ)=1 by norm_num,one_mul] at H
  exact H

#print axioms canonical_cosine_spectral
#print axioms conformal_cosine_spectral
end
end AdS4CFT3.Scalar
