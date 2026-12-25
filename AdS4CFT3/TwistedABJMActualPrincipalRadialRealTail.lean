import AdS4CFT3.TwistedABJMActualPrincipalPhaseTail
import AdS4CFT3.TwistedABJMActualCartanWindingResidualBound
/-! # Original logarithmic matter real-part localization

Unlike the principal log phase which has a finite long-range step,
the real component has no long-range constant. Exact reciprocal
normalized factors show cancellation of all four radial logarithms
under reversal and flavor exchange. On either exponential tail the
true real part is bounded by 6 exp(−|Re s|) independently of angular
wall clearance. In the central radial annulus a genuine divisor
floor d in (0,1] gives a bound 8(log 3−log d) exp(−|Re s|).
Thus the exact radial real Bethe force has a uniform finite-shell
budget with no ad hoc truncation of the microscopic pair sum.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

theorem actual_letter_reciprocal_log_real(z:ℂ)(H:1-Complex.exp z≠0):
    (Complex.log (1-Complex.exp z)).re-(Complex.log (1-Complex.exp (-z))).re=z.re:=by
  have E:(-Complex.exp z)*(1-Complex.exp (-z))=1-Complex.exp z:=by
    rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero z] <;>ring
  have nz:1-Complex.exp (-z)≠0:=by
    intro F
    rw [F,mul_zero] at E
    exact H E.symm
  have M:‖1-Complex.exp z‖=Real.exp z.re*‖1-Complex.exp (-z)‖:=by
    rw [←E,norm_mul,norm_neg,Complex.norm_exp]
  rw [Complex.log_re,Complex.log_re,M,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr nz),Real.log_exp]
  ring

theorem actual_principal_matter_reciprocal_real(θ:Fin 4→ℝ)(s:ℂ)(H:actualPrincipalEdgeStrip θ s):
    (actualPrincipalLogEdge θ s).re+(actualPrincipalLogEdge (actualPrincipalReflectedAngles θ) (-s)).re=0:=by
  have P0:=actual_letter_reciprocal_log_real (s-I*(θ 0:ℂ)) (actual_principal_log_letter_nonzero_factor θ s H 0)
  have P1:=actual_letter_reciprocal_log_real (s-I*(θ 1:ℂ)) (actual_principal_log_letter_nonzero_factor θ s H 1)
  have P2:=actual_letter_reciprocal_log_real (s+I*(θ 2:ℂ)) (actual_principal_log_letter_nonzero_factor θ s H 2)
  have P3:=actual_letter_reciprocal_log_real (s+I*(θ 3:ℂ)) (actual_principal_log_letter_nonzero_factor θ s H 3)
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,one_mul,sub_zero,zero_sub,neg_zero,add_zero] at P0 P1 P2 P3
  simp [actualPrincipalLogEdge,actualPrincipalLogLetter,actualPrincipalReflectedAngles,Complex.add_re,Complex.sub_re]
  rw [show -(s-I*(θ 0:ℂ))= -s+I*(θ 0:ℂ) by ring] at P0
  rw [show -(s-I*(θ 1:ℂ))= -s+I*(θ 1:ℂ) by ring] at P1
  rw [show -(s+I*(θ 2:ℂ))= -s-I*(θ 2:ℂ) by ring] at P2
  rw [show -(s+I*(θ 3:ℂ))= -s-I*(θ 3:ℂ) by ring] at P3
  linarith

theorem actual_small_letter_log_real_bound(a:ℂ)(A:‖a‖≤1/2):
    |(Complex.log (1-a)).re|≤(3/2:ℝ)*‖a‖:=by
  have Q:‖(1-a:ℂ)-1‖=‖a‖:=by rw [show (1-a:ℂ)-1= -a by ring,norm_neg]
  have H:=actual_row_log_defect_norm_le (show ‖(1-a:ℂ)-1‖≤1/2 by rwa [Q])
  rw [Q] at H
  exact (Complex.abs_re_le_norm _).trans H

theorem actual_principal_matter_small_radial_real(θ:Fin 4→ℝ)(s:ℂ)(R:Real.exp s.re≤1/2):
    |(actualPrincipalLogEdge θ s).re|≤6*Real.exp s.re:=by
  have H(a:Fin 4):|(Complex.log (1-actualPrincipalLogLetter θ s a)).re|≤(3/2:ℝ)*Real.exp s.re:=by
    have E:=actual_small_letter_log_real_bound (actualPrincipalLogLetter θ s a) (by rwa [actual_principal_log_letter_modulus])
    rwa [actual_principal_log_letter_modulus] at E
  unfold actualPrincipalLogEdge
  simp only [Complex.add_re,Complex.sub_re]
  let q(a:Fin 4):ℝ:=(Complex.log (1-actualPrincipalLogLetter θ s a)).re
  change |q 2+q 3-q 0-q 1|≤_
  calc
    _≤|q 2+q 3-q 0|+|q 1|:=abs_sub _ _
    _≤|q 2+q 3|+|q 0|+|q 1|:=by linarith [abs_sub (q 2+q 3) (q 0)]
    _≤_:=by
      have J:=abs_add_le (q 2) (q 3)
      change ∀a:Fin 4,|q a|≤(3/2:ℝ)*Real.exp s.re at H
      linarith [J,H 0,H 1,H 2,H 3]

theorem actual_principal_matter_large_radial_real(θ:Fin 4→ℝ)(s:ℂ)
    (H:actualPrincipalEdgeStrip θ s)(R:Real.exp (-s.re)≤1/2):
    |(actualPrincipalLogEdge θ s).re|≤6*Real.exp (-s.re):=by
  have E:=actual_principal_matter_small_radial_real (actualPrincipalReflectedAngles θ) (-s) (by simpa using R)
  have Q:=actual_principal_matter_reciprocal_real θ s H
  rw [show (actualPrincipalLogEdge θ s).re= -(actualPrincipalLogEdge (actualPrincipalReflectedAngles θ) (-s)).re by linarith,abs_neg]
  simpa using E

def actualPrincipalRealTailConstant(d:ℝ):ℝ:=6+8*(Real.log 3-Real.log d)

theorem actual_middle_letter_log_real_bound(a:ℂ){d:ℝ}(d0:0<d)(d1:d≤1)(A:‖a‖≤2)(P:d≤‖1-a‖):
    |(Complex.log (1-a)).re|≤Real.log 3-Real.log d:=by
  have B:‖1-a‖≤3:=by
    calc
      _≤‖(1:ℂ)‖+‖a‖:=norm_sub_le _ _
      _≤3:=by rw [norm_one];linarith
  have L:=Real.log_le_log d0 P
  have U:=Real.log_le_log (d0.trans_le P) B
  have D:Real.log d≤0:=Real.log_nonpos d0.le d1
  have G:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  rw [Complex.log_re]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actual_principal_matter_middle_radial_real(θ:Fin 4→ℝ)(s:ℂ)
    {d:ℝ}(d0:0<d)(d1:d≤1)(R:Real.exp s.re≤2)
    (P:∀a:Fin 4,d≤‖1-actualPrincipalLogLetter θ s a‖):
    |(actualPrincipalLogEdge θ s).re|≤4*(Real.log 3-Real.log d):=by
  let q(a:Fin 4):ℝ:=(Complex.log (1-actualPrincipalLogLetter θ s a)).re
  have H(a:Fin 4):|q a|≤Real.log 3-Real.log d:=
    actual_middle_letter_log_real_bound _ d0 d1 (by rwa [actual_principal_log_letter_modulus]) (P a)
  change |q 2+q 3-q 0-q 1|≤_
  calc
    _≤|q 2+q 3-q 0|+|q 1|:=abs_sub _ _
    _≤|q 2+q 3|+|q 0|+|q 1|:=by linarith [abs_sub (q 2+q 3) (q 0)]
    _≤_:=by linarith [abs_add_le (q 2) (q 3),H 0,H 1,H 2,H 3]

theorem actual_principal_matter_radial_real_tail(θ:Fin 4→ℝ)(s:ℂ)
    (H:actualPrincipalEdgeStrip θ s){d:ℝ}(d0:0<d)(d1:d≤1)
    (P:1/2<Real.exp s.re→Real.exp s.re<2→∀a:Fin 4,d≤‖1-actualPrincipalLogLetter θ s a‖):
    |(actualPrincipalLogEdge θ s).re|≤actualPrincipalRealTailConstant d*Real.exp (-|s.re|):=by
  have G:0≤Real.log 3-Real.log d:=sub_nonneg.mpr (Real.log_le_log d0 (by linarith))
  by_cases S:0≤s.re
  · rw [abs_of_nonneg S]
    by_cases R:Real.exp (-s.re)≤1/2
    · exact (actual_principal_matter_large_radial_real θ s H R).trans
        (mul_le_mul_of_nonneg_right (by unfold actualPrincipalRealTailConstant;linarith) (Real.exp_pos _).le)
    · have A:1/2<Real.exp s.re:=(by
        have E:1≤Real.exp s.re:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr S
        linarith)
      have B:Real.exp s.re<2:=by
        have U:1/2<(Real.exp s.re)⁻¹:=by rw [←Real.exp_neg];exact lt_of_not_ge R
        have V:0<Real.exp s.re:=Real.exp_pos _
        have W:1/2*Real.exp s.re<1:=(lt_div_iff₀ V).mp (by rw [one_div (Real.exp s.re)];exact U)
        linarith
      have C:=actual_principal_matter_middle_radial_real θ s d0 d1 B.le (P A B)
      exact C.trans (by unfold actualPrincipalRealTailConstant;nlinarith [Real.exp_pos (-s.re)])
  · have S':s.re<0:=lt_of_not_ge S
    rw [abs_of_neg S',neg_neg]
    by_cases R:Real.exp s.re≤1/2
    · exact (actual_principal_matter_small_radial_real θ s R).trans
        (mul_le_mul_of_nonneg_right (by unfold actualPrincipalRealTailConstant;linarith) (Real.exp_pos _).le)
    · have B:Real.exp s.re<2:=by
        have E:Real.exp s.re<1:=by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr S'
        linarith
      exact (actual_principal_matter_middle_radial_real θ s d0 d1 B.le (P (lt_of_not_ge R) B)).trans
        (by unfold actualPrincipalRealTailConstant;nlinarith [Real.exp_pos s.re])

#print axioms actual_principal_matter_reciprocal_real
#print axioms actual_principal_matter_radial_real_tail
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
