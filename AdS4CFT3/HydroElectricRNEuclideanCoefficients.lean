import AdS4CFT3.HydroElectricRNPhysicalScaling

/-!
# Screened bulk response at positive Euclidean frequency

The absorptive tail and the large Euclidean response are two independent
projections of the same complex matrix expansion. The second one fixes
the sign in the convergent second moment of a finite-bias contrast.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

theorem positive_real_jet (U V k e t : ℝ) :
    (matrixJet U V k e (t:ℂ)).re=U*t+V*t^2-(k*U/2)*t^3-(3*k*V/4)*t^4+(e*U)*t^5 := by
  simp [matrixJet,←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_add,←Complex.ofReal_sub]

theorem real_inverse_scale (z : ℂ) (x : ℝ) : (z/((x⁻¹:ℝ):ℂ)^5).re=x^5*z.re := by
  rw [←Complex.ofReal_pow,Complex.div_ofReal_re]; simp [div_eq_mul_inv,inv_pow,mul_comm]

/-- At equal temperature, the first and third coefficients cancel on
the positive Euclidean ray before the screening window is removed. -/
theorem euclidean_second_moment {U V V' k e e' : ℝ} {Y Z : ℝ → ℂ}
    (y : Tendsto (fun x:ℝ=>(Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5) atTop (𝓝 0))
    (z : Tendsto (fun x:ℝ=>(Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5) atTop (𝓝 0)) :
    Tendsto (fun x:ℝ=>x^2*(V'-V-x^2*((Z x).re-(Y x).re))) atTop (𝓝 (3*k*(V'-V)/4)) := by
  have d:=Complex.continuous_re.continuousAt.tendsto.comp (z.sub y)
  simp only [sub_zero,Complex.zero_re] at d
  have r:=((d.const_add ((e'-e)*U)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_sub (3*k*(V'-V)/4)
  simp only [add_zero,mul_zero,sub_zero] at r; apply r.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  change 3*k*(V'-V)/4-(((e'-e)*U+(((Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5)-
    ((Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5)).re)*x⁻¹)=_
  rw [Complex.sub_re,real_inverse_scale,real_inverse_scale,Complex.sub_re,Complex.sub_re,
    positive_real_jet,positive_real_jet]
  field_simp [h.ne']; ring

/-- The screened difference also reconstructs the fifth UV coefficient.
This is independent of a real-frequency tail fit and remains meaningful
when the second moment itself vanishes in a particular source channel. -/
theorem euclidean_fifth_contrast {U V V' k e e' : ℝ} {Y Z : ℝ → ℂ}
    (y : Tendsto (fun x:ℝ=>(Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5) atTop (𝓝 0))
    (z : Tendsto (fun x:ℝ=>(Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5) atTop (𝓝 0)) :
    Tendsto (fun x:ℝ=>x^5*((Z x).re-(Y x).re-(V'-V)/x^2+(3*k*(V'-V)/4)/x^4))
      atTop (𝓝 ((e'-e)*U)) := by
  have d:=Complex.continuous_re.continuousAt.tendsto.comp (z.sub y)
  simp only [sub_zero,Complex.zero_re] at d
  have r:=d.add_const ((e'-e)*U); simp only [zero_add] at r
  apply r.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  change (((Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5)-
    ((Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^5)).re+(e'-e)*U=_
  rw [Complex.sub_re,real_inverse_scale,real_inverse_scale,Complex.sub_re,Complex.sub_re,
    positive_real_jet,positive_real_jet]
  field_simp [h.ne']; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
