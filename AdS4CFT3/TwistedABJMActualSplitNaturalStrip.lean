import AdS4CFT3.TwistedABJMActualPrincipalStripLogEdge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # Natural aggregate strip for arbitrary balanced split chemical angles

Centering the lower/upper complementary angle pairs yields the
genuine matter kernel (sinh s+i sin b)/(sinh s−i sin a).
The natural aggregate chamber is −b<Im s<a, where a,b are the
smaller lower/upper centered angles respectively (0<a,b≤π/2).
This is in general wider and asymmetric compared with the
four-individual-letter strict principal chamber.

The analytic log
  log(−i(sinh s+i sin b)) − log(i(sinh s−i sin a)) − πi
is single-valued on this natural strip: each transformed factor
avoids the entire principal log cut. Its genuine slope has
strict negative imaginary part throughout the enlarged strip,
and exact radial-reflection identity. No extra angular margin
or pairwise sign assumption on the four original letters is
needed in this strip. Physical matter normalization is attached
in the following module.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set

def actualSplitNaturalParameters(a b:ℝ):Prop:=0<a∧a≤Real.pi/2∧0<b∧b≤Real.pi/2

def actualSplitNaturalStrip(a b:ℝ)(s:ℂ):Prop:= -b<s.im∧s.im<a

def actualSplitNaturalNumerator(b:ℝ)(s:ℂ):ℂ:=
  -I*(Complex.sinh s+I*(Real.sin b:ℂ))

def actualSplitNaturalDenominator(a:ℝ)(s:ℂ):ℂ:=
  I*(Complex.sinh s-I*(Real.sin a:ℂ))

def actualSplitNaturalLogEdge(a b:ℝ)(s:ℂ):ℂ:=
  Complex.log (actualSplitNaturalNumerator b s)-Complex.log (actualSplitNaturalDenominator a s)-(Real.pi:ℂ)*I

def actualSplitNaturalSlope(a b:ℝ)(s:ℂ):ℂ:=
  Complex.cosh s/(Complex.sinh s+I*(Real.sin b:ℂ))-
    Complex.cosh s/(Complex.sinh s-I*(Real.sin a:ℂ))

theorem actual_split_sinh_parts(s:ℂ):
    (Complex.sinh s).re=Real.sinh s.re*Real.cos s.im∧
      (Complex.sinh s).im=Real.cosh s.re*Real.sin s.im:=by
  have E:Complex.sinh s=Complex.sinh (s.re:ℂ)*Complex.cos (s.im:ℂ)+
      Complex.cosh (s.re:ℂ)*Complex.sin (s.im:ℂ)*I:=by
    rw [mul_assoc,←Complex.sinh_mul_I,←Complex.cosh_mul_I]
    rw [←Complex.sinh_add,Complex.re_add_im]
  rw [E]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sinh_ofReal_re,Complex.sinh_ofReal_im,
    Complex.cosh_ofReal_re,Complex.cosh_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_re,Complex.cos_ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,sub_zero,zero_add,add_zero,mul_one,true_and]

theorem actual_split_cosh_parts(s:ℂ):
    (Complex.cosh s).re=Real.cosh s.re*Real.cos s.im∧
      (Complex.cosh s).im=Real.sinh s.re*Real.sin s.im:=by
  have E:Complex.cosh s=Complex.cosh (s.re:ℂ)*Complex.cos (s.im:ℂ)+
      Complex.sinh (s.re:ℂ)*Complex.sin (s.im:ℂ)*I:=by
    rw [mul_assoc,←Complex.sinh_mul_I,←Complex.cosh_mul_I]
    rw [←Complex.cosh_add,Complex.re_add_im]
  rw [E]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sinh_ofReal_re,Complex.sinh_ofReal_im,
    Complex.cosh_ofReal_re,Complex.cosh_ofReal_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_re,Complex.cos_ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_sub,sub_zero,zero_add,add_zero,mul_one,true_and]

theorem actual_split_natural_trig(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)(S:actualSplitNaturalStrip a b s):
    0<Real.cos s.im∧ -Real.sin b<Real.sin s.im∧Real.sin s.im<Real.sin a:=by
  have X:s.im∈Ioo (-(Real.pi/2)) (Real.pi/2):=⟨by linarith [P.2.2.2,S.1],by linarith [P.2.1,S.2]⟩
  have V:Real.sin (-b)<Real.sin s.im:=Real.strictMonoOn_sin
    ⟨by linarith [P.2.2.2],by linarith [P.2.2.1,Real.pi_pos]⟩ ⟨X.1.le,X.2.le⟩ S.1
  have W:Real.sin s.im<Real.sin a:=Real.strictMonoOn_sin
    ⟨X.1.le,X.2.le⟩ ⟨by linarith [P.1,Real.pi_pos],P.2.1⟩ S.2
  rw [Real.sin_neg] at V
  exact ⟨Real.cos_pos_of_mem_Ioo X,V,W⟩

theorem actual_split_natural_sinh_re_nonzero(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (s:ℂ)(S:actualSplitNaturalStrip a b s)(X:s.re≠0):
    (Complex.sinh s).re≠0:=by
  rw [(actual_split_sinh_parts s).1]
  have E:Real.sinh s.re≠0:=by
    intro H
    apply X
    exact Real.sinh_injective (by simpa using H)
  exact mul_ne_zero E (actual_split_natural_trig a b P s S).1.ne'

theorem actual_split_natural_numerator_slit(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):actualSplitNaturalNumerator b s∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  by_cases X:s.re=0
  · left
    unfold actualSplitNaturalNumerator
    simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.add_im,
      Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,neg_zero,zero_mul,neg_one_mul,mul_zero,
      one_mul,zero_add,zero_sub,neg_neg]
    rw [(actual_split_sinh_parts s).2,X,Real.cosh_zero,one_mul]
    linarith [(actual_split_natural_trig a b P s S).2.1]
  · right
    unfold actualSplitNaturalNumerator
    simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,neg_zero,zero_mul,
      neg_one_mul,mul_zero,one_mul,zero_add,sub_zero,add_zero]
    exact neg_ne_zero.mpr (actual_split_natural_sinh_re_nonzero a b P s S X)

theorem actual_split_natural_denominator_slit(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):actualSplitNaturalDenominator a s∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  by_cases X:s.re=0
  · left
    unfold actualSplitNaturalDenominator
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sub_im,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,one_mul,zero_add,zero_sub]
    rw [(actual_split_sinh_parts s).2,X,Real.cosh_zero,one_mul]
    linarith [(actual_split_natural_trig a b P s S).2.2]
  · right
    unfold actualSplitNaturalDenominator
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,mul_zero,one_mul,zero_add,sub_zero]
    exact actual_split_natural_sinh_re_nonzero a b P s S X

theorem actual_split_natural_factor_nonzero(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    Complex.sinh s+I*(Real.sin b:ℂ)≠0∧Complex.sinh s-I*(Real.sin a:ℂ)≠0:=by
  have N:actualSplitNaturalNumerator b s≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_numerator_slit a b P s S)).2
  have D:actualSplitNaturalDenominator a s≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_denominator_slit a b P s S)).2
  constructor
  · intro H;apply N;unfold actualSplitNaturalNumerator;rw [H,mul_zero]
  · intro H;apply D;unfold actualSplitNaturalDenominator;rw [H,mul_zero]

theorem actual_split_natural_exp_ratio(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)(S:actualSplitNaturalStrip a b s):
    Complex.exp (actualSplitNaturalLogEdge a b s)=
      (Complex.sinh s+I*(Real.sin b:ℂ))/(Complex.sinh s-I*(Real.sin a:ℂ)):=by
  have N:actualSplitNaturalNumerator b s≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_numerator_slit a b P s S)).2
  have D:actualSplitNaturalDenominator a s≠0:=(Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_denominator_slit a b P s S)).2
  unfold actualSplitNaturalLogEdge
  rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_log N,Complex.exp_log D,Complex.exp_pi_mul_I]
  unfold actualSplitNaturalNumerator actualSplitNaturalDenominator
  field_simp [(actual_split_natural_factor_nonzero a b P s S).2,I_ne_zero] <;>ring

theorem actual_split_natural_log_deriv(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)(S:actualSplitNaturalStrip a b s):
    HasDerivAt (actualSplitNaturalLogEdge a b) (actualSplitNaturalSlope a b s) s:=by
  have N:=(((Complex.hasDerivAt_sinh s).add_const (I*(Real.sin b:ℂ))).const_mul (-I)).clog
    (actual_split_natural_numerator_slit a b P s S)
  have D:=(((Complex.hasDerivAt_sinh s).sub_const (I*(Real.sin a:ℂ))).const_mul I).clog
    (actual_split_natural_denominator_slit a b P s S)
  have NN:HasDerivAt (fun z=>Complex.log (actualSplitNaturalNumerator b z))
      (Complex.cosh s/(Complex.sinh s+I*(Real.sin b:ℂ))) s:=by
    exact N.congr_deriv (mul_div_mul_left _ _ (neg_ne_zero.mpr I_ne_zero))
  have DD:HasDerivAt (fun z=>Complex.log (actualSplitNaturalDenominator a z))
      (Complex.cosh s/(Complex.sinh s-I*(Real.sin a:ℂ))) s:=by
    exact D.congr_deriv (mul_div_mul_left _ _ I_ne_zero)
  exact (NN.sub DD).sub_const _

theorem actual_split_natural_slope_numerator_im(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    (Complex.cosh s/(Complex.sinh s+I*(Real.sin b:ℂ))).im=
      -Real.cos s.im*(Real.sin s.im+Real.sin b*Real.cosh s.re)/
        Complex.normSq (Complex.sinh s+I*(Real.sin b:ℂ)):=by
  rw [Complex.div_im]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    one_mul,mul_one,sub_self,zero_add,add_zero]
  rw [(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2,
    (actual_split_cosh_parts s).1,(actual_split_cosh_parts s).2]
  rw [←sub_div]
  have E:Real.sinh s.re*Real.sin s.im*(Real.sinh s.re*Real.cos s.im)-
      Real.cosh s.re*Real.cos s.im*(Real.cosh s.re*Real.sin s.im+Real.sin b)=
      -Real.cos s.im*(Real.sin s.im+Real.sin b*Real.cosh s.re):=by
    calc
      _=Real.cos s.im*Real.sin s.im*(Real.sinh s.re^2-Real.cosh s.re^2)-
          Real.cosh s.re*Real.cos s.im*Real.sin b:=by ring
      _=_:=by rw [show Real.sinh s.re^2-Real.cosh s.re^2= -1 by linarith [Real.cosh_sq_sub_sinh_sq s.re]];ring
  rw [E]

theorem actual_split_natural_slope_denominator_im(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    (Complex.cosh s/(Complex.sinh s-I*(Real.sin a:ℂ))).im=
      Real.cos s.im*(Real.sin a*Real.cosh s.re-Real.sin s.im)/
        Complex.normSq (Complex.sinh s-I*(Real.sin a:ℂ)):=by
  rw [Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    one_mul,mul_one,sub_self,zero_add,add_zero,sub_zero]
  rw [(actual_split_sinh_parts s).1,(actual_split_sinh_parts s).2,
    (actual_split_cosh_parts s).1,(actual_split_cosh_parts s).2]
  rw [←sub_div]
  have E:Real.sinh s.re*Real.sin s.im*(Real.sinh s.re*Real.cos s.im)-
      Real.cosh s.re*Real.cos s.im*(Real.cosh s.re*Real.sin s.im-Real.sin a)=
      Real.cos s.im*(Real.sin a*Real.cosh s.re-Real.sin s.im):=by
    calc
      _=Real.cos s.im*Real.sin s.im*(Real.sinh s.re^2-Real.cosh s.re^2)+
          Real.cosh s.re*Real.cos s.im*Real.sin a:=by ring
      _=_:=by rw [show Real.sinh s.re^2-Real.cosh s.re^2= -1 by linarith [Real.cosh_sq_sub_sinh_sq s.re]];ring
  rw [E]

theorem actual_split_natural_slope_strict_dissipation(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):0< -(actualSplitNaturalSlope a b s).im:=by
  obtain ⟨C,L,U⟩:=actual_split_natural_trig a b P s S
  have A:0<Real.sin a:=Real.sin_pos_of_pos_of_lt_pi P.1 (by linarith [P.2.1,Real.pi_pos])
  have B:0<Real.sin b:=Real.sin_pos_of_pos_of_lt_pi P.2.2.1 (by linarith [P.2.2.2,Real.pi_pos])
  have T:=Real.one_le_cosh s.re
  have L':0<Real.sin s.im+Real.sin b*Real.cosh s.re:=by nlinarith [mul_le_mul_of_nonneg_left T B.le]
  have U':0<Real.sin a*Real.cosh s.re-Real.sin s.im:=by nlinarith [mul_le_mul_of_nonneg_left T A.le]
  have N:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).1
  have D:=Complex.normSq_pos.mpr (actual_split_natural_factor_nonzero a b P s S).2
  unfold actualSplitNaturalSlope
  rw [Complex.sub_im,actual_split_natural_slope_numerator_im a b P s S,
    actual_split_natural_slope_denominator_im a b P s S]
  have Lneg:=div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos C) L') N
  have Upos:=div_pos (mul_pos C U') D
  linarith

theorem actual_split_natural_radial_reflection_strip(a b:ℝ)(s:ℂ)(S:actualSplitNaturalStrip a b s):
    actualSplitNaturalStrip a b (-conj s):=by simpa [actualSplitNaturalStrip,Complex.neg_im,conj_im] using S

theorem actual_split_natural_log_radial_reflection(a b:ℝ)(P:actualSplitNaturalParameters a b)(s:ℂ)
    (S:actualSplitNaturalStrip a b s):
    actualSplitNaturalLogEdge a b (-conj s)=conj (actualSplitNaturalLogEdge a b s)-(2*Real.pi:ℝ)*I:=by
  have N:actualSplitNaturalNumerator b (-conj s)=conj (actualSplitNaturalNumerator b s):=by
    unfold actualSplitNaturalNumerator
    rw [Complex.sinh_neg,Complex.sinh_conj]
    simp only [map_mul,map_neg,map_add,Complex.conj_I,Complex.conj_ofReal]
    ring
  have D:actualSplitNaturalDenominator a (-conj s)=conj (actualSplitNaturalDenominator a s):=by
    unfold actualSplitNaturalDenominator
    rw [Complex.sinh_neg,Complex.sinh_conj]
    simp only [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal]
    ring
  have N0: (actualSplitNaturalNumerator b s).arg≠Real.pi:=
    (Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_numerator_slit a b P s S)).1
  have D0: (actualSplitNaturalDenominator a s).arg≠Real.pi:=
    (Complex.mem_slitPlane_iff_arg.mp (actual_split_natural_denominator_slit a b P s S)).1
  unfold actualSplitNaturalLogEdge
  rw [N,D,Complex.log_conj _ N0,Complex.log_conj _ D0]
  simp
  push_cast
  ring

#print axioms actual_split_natural_exp_ratio
#print axioms actual_split_natural_log_deriv
#print axioms actual_split_natural_slope_strict_dissipation
#print axioms actual_split_natural_log_radial_reflection
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
