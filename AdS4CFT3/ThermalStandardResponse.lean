import AdS4CFT3.ThermalPolarRecurrence

/-! Full complex standard-quantization response of the cone-derivative
distribution and its finite time-tip term: the frequency/H² symbol equals
the independently obtained incoming bulk B/A. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma gamma_half_sq : Complex.Gamma (1/2)^2=(Real.pi:ℂ):=by
  have H:Real.Gamma (1/2)^2=Real.pi:=by rw[Real.Gamma_one_half_eq,Real.sq_sqrt Real.pi_pos.le]
  simpa only[Complex.ofReal_pow,←Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal H
lemma gamma_half_pref : Complex.Gamma (-(1/2))/Complex.Gamma (1/2)= -2:=by
  have H:=Complex.Gamma_add_one (s:=(-(1/2):ℂ)) (by norm_num)
  rw[show -(1/2:ℂ)+1=1/2 by norm_num] at H
  apply (div_eq_iff (Complex.Gamma_ne_zero_of_re_pos (by norm_num:0<(1/2:ℂ).re))).2;linear_combination 2*H

/-- The finite iω contact and the true cone-derivative angular projection
give the whole ingoing response, not just its dissipative part. -/
theorem standard_response {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    I*ω+(∫t in Ioi (0:ℝ),boostPhase ω t*sphericalK xi t)=green (1/2) xi ω:=by
  rw[add_comm,polar_response_recurrence hω xi]
  let a:=aMode (1/2) xi ω;let b:=bMode (1/2) xi ω
  have AB:=upper_real_parts (1/2) xi ω
  have A:0<a.re:=by unfold a;rw[AB.1];linarith
  have B:0<b.re:=by unfold b;rw[AB.2];linarith
  have A0:a≠0:=by intro E;rw[E,Complex.zero_re] at A;exact lt_irrefl _ A
  have B0:b≠0:=by intro E;rw[E,Complex.zero_re] at B;exact lt_irrefl _ B
  have Z:ω^2+I*ω-(angularSpec xi:ℂ)= -4*a*b:=by
    unfold a b aMode bMode gaussA gaussB horizonExp betaMinus angularSpec;push_cast
    linear_combination (ω^2-(xi:ℂ)^2)*Complex.I_sq
  obtain ⟨P,Q⟩:retArg (1/2) (retKp xi (ω+I))=b+1/2 ∧ retArg (1/2) (retKm xi (ω+I))=a+1/2:=by
    unfold retArg retKp retKm a b aMode bMode gaussA gaussB horizonExp betaMinus;push_cast
    constructor <;> linear_combination -(1/2:ℂ)*Complex.I_sq
  have H:=spherical_laplace (ω:=ω+I) (by simp only[Complex.add_im,Complex.I_im];linarith) xi
  unfold retLineValue at H;rw[P,Q,show 1-((1/2:ℝ):ℂ)=1/2 by norm_num,show b+1/2+1/2=b+1 by ring,show a+1/2+1/2=a+1 by ring,Complex.Gamma_add_one a A0,Complex.Gamma_add_one b B0] at H
  have K:(∫t in Ioi (0:ℝ),boostPhase (ω+I) t*sphericalMode xi t)=(Complex.Gamma (b+1/2)*Complex.Gamma (a+1/2))/(2*a*b*Complex.Gamma a*Complex.Gamma b):=by
    apply (eq_div_iff (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) A0) B0) (Complex.Gamma_ne_zero_of_re_pos A)) (Complex.Gamma_ne_zero_of_re_pos B))).2
    field_simp [A0,B0,Complex.Gamma_ne_zero_of_re_pos A,Complex.Gamma_ne_zero_of_re_pos B] at H
    rw[←gamma_half_sq] at H;apply mul_left_cancel₀ (show Complex.Gamma (1/2)^2≠0 from pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num:0<(1/2:ℂ).re)))
    rw[show (2*b+1)/2=b+1/2 by ring,show (2*a+1)/2=a+1/2 by ring] at H
    linear_combination H
  rw[K,Z,green];simp only[Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,gamma_half_pref]
  change -4*a*b*_ = -2*(Complex.Gamma (a+1/2)*Complex.Gamma (b+1/2))/(Complex.Gamma a*Complex.Gamma b)
  field_simp [A0,B0,Complex.Gamma_ne_zero_of_re_pos A,Complex.Gamma_ne_zero_of_re_pos B] <;> ring

#print axioms standard_response
end
end AdS4CFT3.Scalar.Thermal
