import AdS4CFT3.TwistedABJMActualPrincipalMatterPhaseWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Uniform physical phase step with exponentially small radial error

The actual unwrapped matter phase throughout the strict principal
strip approaches 0 on the negative radial tail and −2π on the
positive radial tail. The error bound 4π exp(−|Re s|) is uniform
even as the angular margins approach zero (inside the strip).
This needs the balanced physical four-angle identity and the exact
reciprocal phase relation for each chiral denominator. It is more
than a pointwise radial limit; the uniform estimate can be summed
by actual shell populations and related to the Bethe integer
quantile profiles without any assumed continuum density.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set

theorem actual_small_letter_arg_bound(a:ℂ)(A:‖a‖≤1/2):
    |(Complex.log (1-a)).im|≤Real.pi*‖a‖:=by
  let b:=1-a
  have B:1/2≤‖b‖:=by
    have H:norm (1:ℂ)≤‖b‖+‖a‖:=by rw [←show b+a=(1:ℂ) by unfold b;ring];exact norm_add_le _ _
    rw [norm_one] at H
    linarith
  have P:0<b.re:=by
    change 0<(1-a).re
    rw [Complex.sub_re,Complex.one_re]
    linarith [(le_abs_self a.re).trans (Complex.abs_re_le_norm a)]
  have U:|b.arg|≤Real.pi/2:=(Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl P)).le
  have Sin:=Real.mul_abs_le_abs_sin U
  rw [Complex.sin_arg,abs_div,abs_of_nonneg (norm_nonneg b)] at Sin
  have I:|b.im|≤‖a‖:=by
    unfold b
    simpa [Complex.sub_im] using Complex.abs_im_le_norm a
  have R:|b.im|/‖b‖≤2*‖a‖:=by
    apply (div_le_iff₀ (show 0<‖b‖ by linarith)).mpr
    have Q:=mul_le_mul_of_nonneg_left B (norm_nonneg a)
    nlinarith
  have E:=Sin.trans R
  rw [Complex.log_im]
  change |b.arg|≤Real.pi*‖a‖
  rw [div_mul_eq_mul_div] at E
  have J:2*|b.arg|≤2*‖a‖*Real.pi:=(div_le_iff₀ Real.pi_pos).mp E
  linarith

theorem actual_exp_arg_in_strip(z:ℂ)(H: -Real.pi<z.im∧z.im<Real.pi):
    (Complex.exp z).arg=z.im:=by
  rw [Complex.arg_exp,(toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨H.1,by linarith [H.2]⟩

theorem actual_upper_letter_reciprocal_phase(z:ℂ)(H0:0<z.im)(Hπ:z.im<Real.pi):
    (Complex.log (1-Complex.exp z)).im-(Complex.log (1-Complex.exp (-z))).im=z.im-Real.pi:=by
  have P:=actual_upper_letter_log_phase z H0 Hπ
  have Q:=actual_lower_letter_log_phase (-z) (by simpa using neg_lt_neg Hπ) (by simpa using neg_neg_of_pos H0)
  have C:(Complex.exp z).arg=z.im:=actual_exp_arg_in_strip z ⟨by linarith [Real.pi_pos],Hπ⟩
  have I:0<(Complex.exp z).im:=by
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi H0 Hπ)
  have A:(-Complex.exp z).arg=z.im-Real.pi:=by rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos I,C]
  have nb:1-Complex.exp (-z)≠0:=by
    intro E
    have R:=Q.1
    rw [E,Complex.log_zero,Complex.zero_im] at R
    exact lt_irrefl _ R
  have D:(-Complex.exp z)*(1-Complex.exp (-z))=1-Complex.exp z:=by
    rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero z] <;>ring
  have E:=Complex.arg_mul (neg_ne_zero.mpr (Complex.exp_ne_zero z)) nb (show
      (-Complex.exp z).arg+(1-Complex.exp (-z)).arg∈Ioc (-Real.pi) Real.pi by
        rw [A,←Complex.log_im]
        have B:=Q.1
        have U:=Q.2
        simp only [Complex.neg_im] at U
        exact ⟨by linarith,by linarith [Real.pi_pos]⟩)
  rw [D,A,←Complex.log_im,←Complex.log_im] at E
  linarith

theorem actual_lower_letter_reciprocal_phase(z:ℂ)(Hπ: -Real.pi<z.im)(H0:z.im<0):
    (Complex.log (1-Complex.exp z)).im-(Complex.log (1-Complex.exp (-z))).im=z.im+Real.pi:=by
  have E:=actual_upper_letter_reciprocal_phase (-z) (by simpa using neg_pos.mpr H0)
    (by simpa using neg_lt_neg Hπ)
  simp only [neg_neg,Complex.neg_im] at E
  linarith

def actualPrincipalReflectedAngles(θ:Fin 4→ℝ):Fin 4→ℝ:=
  ![θ 2,θ 3,θ 0,θ 1]

theorem actual_principal_reflected_edge_strip(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    actualPrincipalEdgeStrip (actualPrincipalReflectedAngles θ) (-s):=by
  unfold actualPrincipalEdgeStrip at H ⊢
  change (0<θ 2-(-s).im∧θ 2-(-s).im<Real.pi)∧
    (0<θ 3-(-s).im∧θ 3-(-s).im<Real.pi)∧
    (0<(-s).im+θ 0∧(-s).im+θ 0<Real.pi)∧0<(-s).im+θ 1∧(-s).im+θ 1<Real.pi
  simp only [Complex.neg_im]
  rcases H with ⟨⟨A0,B0⟩,⟨A1,B1⟩,⟨A2,B2⟩,A3,B3⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem actual_principal_matter_reciprocal_phase(θ:Fin 4→ℝ)(s:ℂ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(H:actualPrincipalEdgeStrip θ s):
    (actualPrincipalLogEdge θ s).im+(actualPrincipalLogEdge (actualPrincipalReflectedAngles θ) (-s)).im= -2*Real.pi:=by
  have P0:=actual_lower_letter_reciprocal_phase (s-I*(θ 0:ℂ))
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.1.2])
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.1.1])
  have P1:=actual_lower_letter_reciprocal_phase (s-I*(θ 1:ℂ))
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.2.1.2])
    (by simp [Complex.sub_im,Complex.mul_im];linarith [H.2.1.1])
  have P2:=actual_upper_letter_reciprocal_phase (s+I*(θ 2:ℂ))
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.1.1])
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.1.2])
  have P3:=actual_upper_letter_reciprocal_phase (s+I*(θ 3:ℂ))
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.2.1])
    (by simp [Complex.add_im,Complex.mul_im];linarith [H.2.2.2.2])
  rw [Fin.sum_univ_four] at Bal
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add] at P0 P1 P2 P3
  simp [actualPrincipalLogEdge,actualPrincipalLogLetter,actualPrincipalReflectedAngles,Complex.add_im,Complex.sub_im]
  rw [show -(s-I*(θ 0:ℂ))= -s+I*(θ 0:ℂ) by ring] at P0
  rw [show -(s-I*(θ 1:ℂ))= -s+I*(θ 1:ℂ) by ring] at P1
  rw [show -(s+I*(θ 2:ℂ))= -s-I*(θ 2:ℂ) by ring] at P2
  rw [show -(s+I*(θ 3:ℂ))= -s-I*(θ 3:ℂ) by ring] at P3
  linarith

theorem actual_principal_log_letter_modulus(θ:Fin 4→ℝ)(s:ℂ)(a:Fin 4):
    ‖actualPrincipalLogLetter θ s a‖=Real.exp s.re:=by
  fin_cases a <;>simp [actualPrincipalLogLetter,Complex.norm_exp,Complex.mul_re,Complex.add_re,Complex.sub_re]

theorem actual_principal_matter_small_radial_phase(θ:Fin 4→ℝ)(s:ℂ)(R:Real.exp s.re≤1/2):
    |(actualPrincipalLogEdge θ s).im|≤4*Real.pi*Real.exp s.re:=by
  have H(a:Fin 4):|(Complex.log (1-actualPrincipalLogLetter θ s a)).im|≤Real.pi*Real.exp s.re:=by
    have E:=actual_small_letter_arg_bound (actualPrincipalLogLetter θ s a) (by rwa [actual_principal_log_letter_modulus])
    rwa [actual_principal_log_letter_modulus] at E
  unfold actualPrincipalLogEdge
  simp only [Complex.add_im,Complex.sub_im]
  calc
    _≤|(Complex.log (1-actualPrincipalLogLetter θ s 2)).im+(Complex.log (1-actualPrincipalLogLetter θ s 3)).im-
      (Complex.log (1-actualPrincipalLogLetter θ s 0)).im|+|(Complex.log (1-actualPrincipalLogLetter θ s 1)).im|:=abs_sub _ _
    _≤|(Complex.log (1-actualPrincipalLogLetter θ s 2)).im+(Complex.log (1-actualPrincipalLogLetter θ s 3)).im|+
      |(Complex.log (1-actualPrincipalLogLetter θ s 0)).im|+|(Complex.log (1-actualPrincipalLogLetter θ s 1)).im|:=by
      linarith [abs_sub ((Complex.log (1-actualPrincipalLogLetter θ s 2)).im+
        (Complex.log (1-actualPrincipalLogLetter θ s 3)).im) (Complex.log (1-actualPrincipalLogLetter θ s 0)).im]
    _≤_:=by
      have J:=abs_add_le ((Complex.log (1-actualPrincipalLogLetter θ s 2)).im) ((Complex.log (1-actualPrincipalLogLetter θ s 3)).im)
      linarith [J,H 0,H 1,H 2,H 3]

def actualPrincipalRadialPhaseStep(s:ℂ):ℝ:=if 0<s.re then -(2*Real.pi) else 0

theorem actual_principal_matter_phase_radial_tail(θ:Fin 4→ℝ)(s:ℂ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(H:actualPrincipalEdgeStrip θ s):
    |(actualPrincipalLogEdge θ s).im-actualPrincipalRadialPhaseStep s|≤4*Real.pi*Real.exp (-|s.re|):=by
  have P:=actual_principal_matter_phase_window θ s Bal H
  by_cases S:0<s.re
  · unfold actualPrincipalRadialPhaseStep
    rw [if_pos S,abs_of_pos S]
    by_cases R:Real.exp (-s.re)≤1/2
    · have E:=actual_principal_matter_small_radial_phase (actualPrincipalReflectedAngles θ) (-s) (by simpa using R)
      have Q:=actual_principal_matter_reciprocal_phase θ s Bal H
      have D:(actualPrincipalLogEdge θ s).im- -(2*Real.pi)= -(actualPrincipalLogEdge (actualPrincipalReflectedAngles θ) (-s)).im:=by linarith
      rw [D,abs_neg]
      simpa using E
    · have L:=abs_le.mpr (show -(2*Real.pi)≤(actualPrincipalLogEdge θ s).im- -(2*Real.pi)∧
        (actualPrincipalLogEdge θ s).im- -(2*Real.pi)≤2*Real.pi from ⟨by linarith [Real.pi_pos],by linarith⟩)
      exact L.trans (by nlinarith [Real.pi_pos])
  · unfold actualPrincipalRadialPhaseStep
    rw [if_neg S,sub_zero,abs_of_nonpos (le_of_not_gt S),neg_neg]
    by_cases R:Real.exp s.re≤1/2
    · exact actual_principal_matter_small_radial_phase θ s R
    · have L:=abs_le.mpr (show -(2*Real.pi)≤(actualPrincipalLogEdge θ s).im∧
        (actualPrincipalLogEdge θ s).im≤2*Real.pi from ⟨by linarith [P.1],by linarith [Real.pi_pos]⟩)
      exact L.trans (by nlinarith [Real.pi_pos])

#print axioms actual_principal_matter_reciprocal_phase
#print axioms actual_principal_matter_phase_radial_tail
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
