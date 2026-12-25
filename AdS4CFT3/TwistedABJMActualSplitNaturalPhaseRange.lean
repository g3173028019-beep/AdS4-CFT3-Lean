import AdS4CFT3.TwistedABJMActualSplitNaturalStrip
/-! # Exact split natural-strip occupation range and radial phase

For the true aggregate logarithm on −b<Im s<a, its phase is
strictly between −2π and 0, and is exactly −π at Re s=0.
Positive radial separation has phase (−2π,−π); negative
separation has (−π,0). The transformed numerator and denominator
have opposite nonzero imaginary parts; their argument difference
cannot wrap by an extra 2π because its sine has the fixed sign
of −sinh(Re s) cos(Im s)(sin a+sin b). This is the actual
unwrapped branch, not a modulo-2π estimate.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex

theorem actual_split_natural_factor_components(a b:ℝ)(s:ℂ):
    (actualSplitNaturalNumerator b s).re=Real.sin b+(Complex.sinh s).im∧
    (actualSplitNaturalNumerator b s).im= -(Complex.sinh s).re∧
    (actualSplitNaturalDenominator a s).re=Real.sin a-(Complex.sinh s).im∧
    (actualSplitNaturalDenominator a s).im=(Complex.sinh s).re:=by
  unfold actualSplitNaturalNumerator actualSplitNaturalDenominator
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,one_mul,neg_zero,neg_one_mul,zero_add,add_zero,sub_zero,zero_sub,neg_neg]
  simp [add_comm]

theorem actual_split_natural_phase_as_argument(a b:ℝ)(s:ℂ):
    (actualSplitNaturalLogEdge a b s).im=
      (actualSplitNaturalNumerator b s).arg-(actualSplitNaturalDenominator a s).arg-Real.pi:=by
  unfold actualSplitNaturalLogEdge
  simp [Complex.sub_im,Complex.mul_im,Complex.log_im]

theorem actual_split_natural_phase_positive_radial(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(T:0<s.re):
    -2*Real.pi<(actualSplitNaturalLogEdge a b s).im∧(actualSplitNaturalLogEdge a b s).im< -Real.pi:=by
  let z:=actualSplitNaturalNumerator b s
  let w:=actualSplitNaturalDenominator a s
  let X:ℝ:=(Complex.sinh s).re
  have X0:0<X:=by
    unfold X
    rw [(actual_split_sinh_parts s).1]
    exact mul_pos (Real.sinh_pos_iff.mpr T) (actual_split_natural_trig a b P s S).1
  obtain ⟨ZR,ZI,WR,WI⟩:=actual_split_natural_factor_components a b s
  have ZI':z.im= -X:=ZI
  have WI':w.im=X:=WI
  have zn:z≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_numerator_slit a b P s S)).2
  have wn:w≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_denominator_slit a b P s S)).2
  have ZA:z.arg<0:=Complex.arg_neg_iff.mpr (by rw [ZI'];linarith)
  have WA:0<w.arg:=lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (by rw [WI'];exact X0.le))
    (fun H=>by have E:=(Complex.arg_eq_zero_iff.mp H.symm).2;rw [WI'] at E;linarith)
  have A0:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B0:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have Sin:Real.sin (z.arg-w.arg)= -X*(Real.sin a+Real.sin b)/(‖z‖*‖w‖):=by
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg zn,Complex.cos_arg wn]
    have ZR':z.re=Real.sin b+(Complex.sinh s).im:=ZR
    have WR':w.re=Real.sin a-(Complex.sinh s).im:=WR
    rw [ZI',WI',ZR',WR']
    field_simp [norm_ne_zero_iff.mpr zn,norm_ne_zero_iff.mpr wn]
    <;>ring
  have SinNeg:Real.sin (z.arg-w.arg)<0:=by
    rw [Sin]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos X0) (add_pos A0 B0))
      (mul_pos (norm_pos_iff.mpr zn) (norm_pos_iff.mpr wn))
  have Bound: -Real.pi<z.arg-w.arg:=by
    by_contra! Q
    have H:z.arg-w.arg+2*Real.pi∈Set.Icc 0 Real.pi:=
      ⟨by linarith [Complex.neg_pi_lt_arg z,Complex.arg_le_pi w],by linarith⟩
    have V:=Real.sin_nonneg_of_mem_Icc H
    rw [Real.sin_add_two_pi] at V
    exact (not_le_of_gt SinNeg) V
  rw [actual_split_natural_phase_as_argument]
  change -2*Real.pi<z.arg-w.arg-Real.pi∧z.arg-w.arg-Real.pi< -Real.pi
  exact ⟨by linarith,by linarith⟩

theorem actual_split_natural_phase_zero_radial(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(T:s.re=0):
    (actualSplitNaturalLogEdge a b s).im= -Real.pi:=by
  obtain ⟨ZR,ZI,WR,WI⟩:=actual_split_natural_factor_components a b s
  rw [(actual_split_sinh_parts s).1,T,Real.sinh_zero,zero_mul] at ZI WI
  rw [(actual_split_sinh_parts s).2,T,Real.cosh_zero,one_mul] at ZR WR
  have H:=actual_split_natural_trig a b P s S
  have A:(actualSplitNaturalNumerator b s).arg=0:=Complex.arg_eq_zero_iff.mpr
    ⟨by rw [ZR];linarith [H.2.1],by simpa using ZI⟩
  have B:(actualSplitNaturalDenominator a s).arg=0:=Complex.arg_eq_zero_iff.mpr
    ⟨by rw [WR];linarith [H.2.2],WI⟩
  rw [actual_split_natural_phase_as_argument,A,B,sub_self,zero_sub]

theorem actual_split_natural_phase_negative_radial(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s)(T:s.re<0):
    -Real.pi<(actualSplitNaturalLogEdge a b s).im∧(actualSplitNaturalLogEdge a b s).im<0:=by
  have E:=actual_split_natural_phase_positive_radial a b P (-conj s)
    (actual_split_natural_radial_reflection_strip a b s S) (by simpa using neg_pos.mpr T)
  rw [actual_split_natural_log_radial_reflection a b P s S] at E
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_mul,zero_add] at E
  constructor <;>linarith [E.1,E.2]

theorem actual_split_natural_phase_range(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)(S:actualSplitNaturalStrip a b s):
    -2*Real.pi<(actualSplitNaturalLogEdge a b s).im∧(actualSplitNaturalLogEdge a b s).im<0:=by
  rcases lt_trichotomy s.re 0 with T|T|T
  · have E:=actual_split_natural_phase_negative_radial a b P s S T
    exact ⟨by linarith [E.1,Real.pi_pos],E.2⟩
  · rw [actual_split_natural_phase_zero_radial a b P s S T]
    constructor <;>linarith [Real.pi_pos]
  · have E:=actual_split_natural_phase_positive_radial a b P s S T
    exact ⟨E.1,by linarith [E.2,Real.pi_pos]⟩

#print axioms actual_split_natural_phase_positive_radial
#print axioms actual_split_natural_phase_range
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
