import Mathlib.Analysis.Real.Pi.Bounds
import AdS4CFT3.TwistedABJMActualSplitNaturalPhaseRange
import AdS4CFT3.TwistedABJMActualCartanWindingResidualBound
/-! # Uniform radial phase tail of the true split aggregate branch

The centered physical sinh quotient approaches 1 on either
radial exterior. At |Re s| large, its genuine difference from
1 is bounded by 8 exp(−|Re s|), uniformly in the whole natural
asymmetric angular strip. The exact half-strip phase range
identifies the correct principal logarithm plus the physical
−2π radial step; we therefore get
 |Im E−(−2π 1_{Re s>0})|≤16π exp(−|Re s|).
No angular clearance assumption survives in this tail estimate.
This gives the true fixed-angle phase primitive coercivity
for arbitrary split angles, not a new discrete phase ansatz.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

theorem actual_split_sinh_norm_radial_lower(s:ℂ):
    Real.exp s.re-Real.exp (-s.re)≤2*‖Complex.sinh s‖:=by
  have E:Complex.exp s=2*Complex.sinh s+Complex.exp (-s):=by unfold Complex.sinh;ring
  have H:‖Complex.exp s‖≤‖2*Complex.sinh s‖+‖Complex.exp (-s)‖:=by
    nth_rw 1 [E];exact norm_add_le _ _
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at H
  linarith

theorem actual_split_natural_matter_small_defect_positive_tail(a b:ℝ)
    (P:actualSplitNaturalParameters a b)(s:ℂ)(S:actualSplitNaturalStrip a b s)
    (T:Real.exp (-s.re)≤1/16):
    ‖Complex.exp (actualSplitNaturalLogEdge a b s)-1‖≤8*Real.exp (-s.re):=by
  let ρ:=Real.exp (-s.re)
  let d:=Complex.sinh s-I*(Real.sin a:ℂ)
  have ρ0:0<ρ:=Real.exp_pos _
  have D:d≠0:=(actual_split_natural_factor_nonzero a b P s S).2
  have A:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have Q:‖Complex.sinh s‖≤‖d‖+Real.sin a:=by
    have E:Complex.sinh s=d+I*(Real.sin a:ℂ):=by unfold d;ring
    nth_rw 1 [E]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A,one_mul])
  have H:=actual_split_sinh_norm_radial_lower s
  change Real.exp s.re-ρ≤_ at H
  have E:ρ*Real.exp s.re=1:=by unfold ρ;rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have H1:=mul_le_mul_of_nonneg_left H ρ0.le
  have H2:=mul_le_mul_of_nonneg_left Q ρ0.le
  have A1:=Real.sin_le_one a
  have B1:=Real.sin_le_one b
  have ρ1:ρ≤1/16:=T
  have H3:=mul_le_mul_of_nonneg_left A1 ρ0.le
  have H4:=mul_le_mul_of_nonneg_left ρ1 ρ0.le
  have N:1/4≤ρ*‖d‖:=by
    rw [mul_sub,E] at H1
    nlinarith [H1,H2,H3,H4,ρ1]
  have J:Complex.exp (actualSplitNaturalLogEdge a b s)-1=I*((Real.sin a+Real.sin b:ℝ):ℂ)/d:=by
    rw [actual_split_natural_exp_ratio a b P s S]
    change (Complex.sinh s+I*(Real.sin b:ℂ))/d-1=_
    field_simp [D]
    unfold d
    push_cast
    ring
  rw [J,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  apply (div_le_iff₀ (norm_pos_iff.mpr D)).mpr
  nlinarith [N]

theorem actual_split_natural_log_positive_tail(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(R:0<s.re)(T:Real.exp (-s.re)≤1/16):
    ‖actualSplitNaturalLogEdge a b s+(2*Real.pi:ℝ)*I‖≤12*Real.exp (-s.re):=by
  let E:=actualSplitNaturalLogEdge a b s
  have H:=actual_split_natural_phase_positive_radial a b P s S R
  have I0:(E+(2*Real.pi:ℝ)*I).im=E.im+2*Real.pi:=by simp [Complex.add_im,Complex.mul_im]
  have J:Complex.log (Complex.exp (E+(2*Real.pi:ℝ)*I))=E+(2*Real.pi:ℝ)*I:=
    Complex.log_exp (by rw [I0];linarith [H.1,Real.pi_pos]) (by rw [I0];linarith [H.2])
  have E0:Complex.exp ((2*Real.pi:ℝ)*I)=1:=by push_cast;exact Complex.exp_two_pi_mul_I
  rw [Complex.exp_add,E0,mul_one] at J
  have D:‖Complex.exp E-1‖≤8*Real.exp (-s.re):=actual_split_natural_matter_small_defect_positive_tail a b P s S T
  have Q:‖Complex.exp E-1‖≤1/2:=D.trans (by linarith)
  have V:=actual_row_log_defect_norm_le Q
  rw [J] at V
  exact V.trans (by linarith)

theorem actual_split_natural_phase_positive_tail(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(R:0<s.re):
    |(actualSplitNaturalLogEdge a b s).im+2*Real.pi|≤16*Real.pi*Real.exp (-s.re):=by
  let E:=actualSplitNaturalLogEdge a b s
  have H:=actual_split_natural_phase_positive_radial a b P s S R
  by_cases T:Real.exp (-s.re)≤1/16
  · have U:=actual_split_natural_log_positive_tail a b P s S R T
    have V:|(E+(2*Real.pi:ℝ)*I).im|≤‖E+(2*Real.pi:ℝ)*I‖:=Complex.abs_im_le_norm _
    have W: (E+(2*Real.pi:ℝ)*I).im=E.im+2*Real.pi:=by simp [Complex.add_im,Complex.mul_im]
    rw [W] at V
    exact (V.trans U).trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (Real.exp_pos _).le)
  · have A:|E.im+2*Real.pi|≤Real.pi:=abs_le.mpr ⟨by linarith [H.1,Real.pi_pos],by linarith [H.2]⟩
    exact A.trans (by nlinarith [Real.pi_pos])

theorem actual_split_natural_phase_radial_tail(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    |(actualSplitNaturalLogEdge a b s).im-(if 0<s.re then -(2*Real.pi) else 0)|≤
      16*Real.pi*Real.exp (-|s.re|):=by
  by_cases T:0<s.re
  · rw [if_pos T,abs_of_pos T]
    have E:=actual_split_natural_phase_positive_tail a b P s S T
    simpa [sub_eq_add_neg] using E
  · have R:s.re≤0:=le_of_not_gt T
    rw [if_neg T,sub_zero,abs_of_nonpos R,neg_neg]
    rcases eq_or_lt_of_le R with H|H
    · rw [actual_split_natural_phase_zero_radial a b P s S H,H,Real.exp_zero,mul_one,abs_neg,abs_of_pos Real.pi_pos]
      linarith [Real.pi_pos]
    · have E:=actual_split_natural_phase_positive_tail a b P (-conj s)
        (actual_split_natural_radial_reflection_strip a b s S) (by simpa using neg_pos.mpr H)
      rw [actual_split_natural_log_radial_reflection a b P s S] at E
      simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add,Complex.neg_re,Complex.conj_re,neg_neg] at E
      rw [show -(actualSplitNaturalLogEdge a b s).im-2*Real.pi+2*Real.pi= -(actualSplitNaturalLogEdge a b s).im by ring,
        abs_neg] at E
      exact E

#print axioms actual_split_natural_log_positive_tail
#print axioms actual_split_natural_phase_radial_tail
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
