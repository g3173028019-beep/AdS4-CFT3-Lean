import AdS4CFT3.HydroElectricRNEuclideanCoefficients

/-!
# Fourth subtracted moment from the sixth Euclidean coefficient

On the positive Euclidean axis all six terms contribute to the real
readout. At equal temperature the universal leading and cubic terms
cancel; the quartic signed moment is obtained only *after* subtracting
the constant tail of ω⁴ times the finite-bias absorptive density.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

theorem real_sixth_inverse_scale (z : ℂ) (x : ℝ) :
    (z/((x⁻¹:ℝ):ℂ)^6).re=x^6*z.re := by
  rw [←Complex.ofReal_pow,Complex.div_ofReal_re];simp [div_eq_mul_inv,inv_pow,mul_comm]

theorem euclidean_fourth_subtracted {U V V' k e e' W W' : ℝ} {Y Z : ℝ→ℂ}
    (y : Tendsto (fun x:ℝ=>(Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^6) atTop (𝓝 (W:ℂ)))
    (z : Tendsto (fun x:ℝ=>(Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^6) atTop (𝓝 (W':ℂ))) :
    Tendsto (fun x:ℝ=>x^2*(3*k*(V'-V)/4)-x^4*(V'-V)+x^6*((Z x).re-(Y x).re)-x*((e'-e)*U))
      atTop (𝓝 (W'-W)) := by
  have d:=Complex.continuous_re.continuousAt.tendsto.comp (z.sub y)
  simp only [Complex.sub_re,Complex.ofReal_re] at d
  apply d.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  change (((Z x-matrixJet U V' k e' ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^6)-
    ((Y x-matrixJet U V k e ((x⁻¹:ℝ):ℂ))/((x⁻¹:ℝ):ℂ)^6)).re=_
  rw [Complex.sub_re,real_sixth_inverse_scale,real_sixth_inverse_scale,Complex.sub_re,Complex.sub_re,
    positive_real_jet,positive_real_jet];field_simp [p.ne'];ring

/-- Even-order causal coefficients carry no absorptive component on
the oscillatory edge; in particular W affects the integral but not
the subtraction constant. -/
theorem sixth_edge_absorption (W t : ℝ) : ((W:ℂ)*(edge t)^6).im=0 := by
  unfold edge;rw [mul_pow];norm_num [Complex.mul_im,pow_succ,Complex.I_sq]

theorem seventh_im_bound {z p : ℂ} {E : ℝ} (h : ‖z-p‖≤E) :
    |z.im-p.im|≤E := (Complex.abs_im_le_norm (z-p)).trans h

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
