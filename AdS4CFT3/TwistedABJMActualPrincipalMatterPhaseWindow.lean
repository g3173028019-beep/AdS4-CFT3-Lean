import AdS4CFT3.TwistedABJMActualPrincipalStripLogEdge
/-! # Exact physical principal matter phase window (−2π,0)

For a letter exp(x+iφ) in the upper half-plane, the principal
argument of 1−letter lies strictly between φ−π and 0.
For a lower half-plane letter it lies strictly between 0 and φ+π.
The proof is an exact sine-of-argument comparison, not a radial
asymptotic. In the genuine four-flavor normalized matter log,
the two upper terms and two negative lower terms combine. With
balanced physical sum Δ_a=2π the total matter log imaginary part
is strictly between −2π and 0 throughout the whole prime
unwrapped strip. This supplies the physical Bethe integer label
range without assuming special phases, radial spacing or saddles.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem actual_one_minus_exp_arg_sine(z:ℂ)(H:1-Complex.exp z≠0):
    Real.sin (Complex.arg (1-Complex.exp z)-z.im)= -Real.sin z.im/‖1-Complex.exp z‖:=by
  rw [Real.sin_sub,Complex.sin_arg,Complex.cos_arg H]
  simp only [Complex.sub_im,Complex.one_im,Complex.sub_re,Complex.one_re,zero_sub,Complex.exp_im,Complex.exp_re]
  ring

theorem actual_upper_letter_log_phase(z:ℂ)(H0:0<z.im)(Hπ:z.im<Real.pi):
    z.im-Real.pi<(Complex.log (1-Complex.exp z)).im∧(Complex.log (1-Complex.exp z)).im<0:=by
  let b:=1-Complex.exp z
  have S:0<Real.sin z.im:=Real.sin_pos_of_pos_of_lt_pi H0 Hπ
  have I:b.im<0:=by
    unfold b;rw [Complex.sub_im,Complex.one_im,zero_sub,Complex.exp_im]
    exact neg_neg_of_pos (mul_pos (Real.exp_pos _) S)
  have nb:b≠0:=by intro h;rw [h,Complex.zero_im] at I;linarith
  have A:Complex.arg b<0:=Complex.arg_neg_iff.mpr I
  have B: -Real.pi<Complex.arg b:=Complex.neg_pi_lt_arg _
  have E:Real.sin (Complex.arg b-z.im)= -Real.sin z.im/‖b‖:=actual_one_minus_exp_arg_sine z nb
  have T:0<Real.sin (Complex.arg b-z.im+Real.pi):=by
    rw [Real.sin_add_pi,E,neg_div,neg_neg]
    exact div_pos S (norm_pos_iff.mpr nb)
  have L: -Real.pi≤Complex.arg b-z.im+Real.pi:=by linarith
  have D:0<Complex.arg b-z.im+Real.pi:=by
    by_contra! h
    exact (not_le_of_gt T) (Real.sin_nonpos_of_nonpos_of_neg_pi_le h L)
  simpa only [Complex.log_im] using (show z.im-Real.pi<Complex.arg b∧Complex.arg b<0 from ⟨by linarith,A⟩)

theorem actual_lower_letter_log_phase(z:ℂ)(Hπ: -Real.pi<z.im)(H0:z.im<0):
    0<(Complex.log (1-Complex.exp z)).im∧(Complex.log (1-Complex.exp z)).im<z.im+Real.pi:=by
  let b:=1-Complex.exp z
  have S:Real.sin z.im<0:=by
    have h:0<Real.sin (-z.im):=Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at h
    linarith
  have I:0<b.im:=by
    unfold b
    rw [Complex.sub_im,Complex.one_im,zero_sub,Complex.exp_im]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) S)
  have nb:b≠0:=by intro h;rw [h,Complex.zero_im] at I;linarith
  have a0:0≤Complex.arg b:=Complex.arg_nonneg_iff.mpr I.le
  have ane:Complex.arg b≠0:=fun h=>(ne_of_gt I) (Complex.arg_eq_zero_iff.mp h).2
  have A:0<Complex.arg b:=lt_of_le_of_ne a0 ane.symm
  have B:Complex.arg b≤Real.pi:=Complex.arg_le_pi _
  have E:Real.sin (Complex.arg b-z.im)= -Real.sin z.im/‖b‖:=actual_one_minus_exp_arg_sine z nb
  have T:Real.sin (Complex.arg b-z.im-Real.pi)<0:=by
    rw [Real.sin_sub_pi,E,neg_div,neg_neg]
    exact div_neg_of_neg_of_pos S (norm_pos_iff.mpr nb)
  have U:Complex.arg b-z.im-Real.pi≤Real.pi:=by linarith
  have D:Complex.arg b-z.im-Real.pi<0:=by
    by_contra! h
    exact (not_le_of_gt T) (Real.sin_nonneg_of_nonneg_of_le_pi h U)
  simpa only [Complex.log_im] using (show 0<Complex.arg b∧Complex.arg b<z.im+Real.pi from ⟨A,by linarith⟩)

theorem actual_principal_matter_phase_window(θ:Fin 4→ℝ)(s:ℂ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(H:actualPrincipalEdgeStrip θ s):
    -2*Real.pi<(actualPrincipalLogEdge θ s).im∧(actualPrincipalLogEdge θ s).im<0:=by
  have P0:=actual_lower_letter_log_phase (s-I*(θ 0:ℂ))
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.1.2])
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.1.1])
  have P1:=actual_lower_letter_log_phase (s-I*(θ 1:ℂ))
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.2.1.2])
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.2.1.1])
  have P2:=actual_upper_letter_log_phase (s+I*(θ 2:ℂ))
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.1.1])
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.1.2])
  have P3:=actual_upper_letter_log_phase (s+I*(θ 3:ℂ))
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.2.1])
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.2.2])
  rw [Fin.sum_univ_four] at Bal
  simp only [actualPrincipalLogEdge,actualPrincipalLogLetter,Complex.add_im,Complex.sub_im] at *
  change -2*Real.pi<(Complex.log (1-Complex.exp (s+I*(θ 2:ℂ)))).im+
      (Complex.log (1-Complex.exp (s+I*(θ 3:ℂ)))).im-
      (Complex.log (1-Complex.exp (s-I*(θ 0:ℂ)))).im-
      (Complex.log (1-Complex.exp (s-I*(θ 1:ℂ)))).im∧
    (Complex.log (1-Complex.exp (s+I*(θ 2:ℂ)))).im+
      (Complex.log (1-Complex.exp (s+I*(θ 3:ℂ)))).im-
      (Complex.log (1-Complex.exp (s-I*(θ 0:ℂ)))).im-
      (Complex.log (1-Complex.exp (s-I*(θ 1:ℂ)))).im<0
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,one_mul,zero_add] at P0 P1 P2 P3
  constructor <;>linarith [P0.1,P0.2,P1.1,P1.2,P2.1,P2.2,P3.1,P3.2]

#print axioms actual_principal_matter_phase_window
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
