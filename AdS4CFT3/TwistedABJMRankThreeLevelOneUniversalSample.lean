import AdS4CFT3.TwistedABJMRankThreeLevelOneSecondaryPolynomial
import AdS4CFT3.TwistedABJMRankThreeSquareRationalBezout
import AdS4CFT3.TwistedABJMRankThreeSquareRationalSwapBezout
/-! # No common algebraic root of the universally reduced polynomials at the sample
After general physical cancellations (valid throughout the balanced
chemical chamber), the reduced quartic and secondary polynomial
specialize at the exact rational physical point to the previously
certified quartic/quintic pair, with at most one extra linear
factor in the second polynomial. The quartic is nonzero at this
remaining divisor. Thus the two universally canceled polynomial
values have no common complex root even without any physical
admissibility condition at the sample itself. This stronger
fact permits an open-neighborhood exclusion through compact
root control, unlike cancellation of factors that happen only
at a singular parameter. Both inequivalent orientations are
verified independently. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem rational_universal_quartic(z:ℂ):
    75*levelOneSquareQuartic rationalSquareY z=((-9-3*I)/5)*rationalSquareQuartic z:=by
  unfold levelOneSquareQuartic rationalSquareQuartic
  norm_num [rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

theorem rational_swap_universal_quartic(z:ℂ):
    75*levelOneSquareQuartic rationalSquareSwapY z=((-27+39*I)/25)*rationalSwapQuartic z:=by
  unfold levelOneSquareQuartic rationalSwapQuartic
  norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

set_option maxHeartbeats 500000 in
theorem rational_universal_secondary(z:ℂ):
    250*levelOneSquareSecondaryPolynomial rationalSquareY z rationalSquareR=
      ((-2-2*I)/7)*rationalSquareFactorB z*rationalSquareQuintic z:=by
  unfold levelOneSquareSecondaryPolynomial levelOneSquareCN levelOneSquareBD levelOneSquareBN
    levelOneSquareCD levelOneSquareAN levelOneSquareAD rationalSquareFactorB rationalSquareQuintic
  rw [rational_square_matter_exterior,rational_square_K,rational_square_numerator_inverse,rational_square_factor_inverse]
  norm_num [rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

set_option maxHeartbeats 500000 in
theorem rational_swap_universal_secondary(z:ℂ):
    20*levelOneSquareSecondaryPolynomial rationalSquareSwapY z rationalSquareR=
      ((-44+8*I)/175)*rationalSquareFactorB z*rationalSwapQuintic z:=by
  unfold levelOneSquareSecondaryPolynomial levelOneSquareCN levelOneSquareBD levelOneSquareBN
    levelOneSquareCD levelOneSquareAN levelOneSquareAD rationalSquareFactorB rationalSwapQuintic
  rw [rational_square_swap_matter_exterior,rational_square_swap_K,rational_square_swap_numerator_inverse,
    rational_square_swap_factor_inverse]
  norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

theorem rational_quartic_nonzero_at_B:rationalSquareQuartic ((4-3*I)/5)≠0:=by
  intro H
  have E:=congrArg Complex.re H
  norm_num [rationalSquareQuartic,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at E

theorem rational_swap_quartic_nonzero_at_B:rationalSwapQuartic ((4-3*I)/5)≠0:=by
  intro H
  have E:=congrArg Complex.re H
  norm_num [rationalSwapQuartic,pow_succ,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at E

theorem rational_universal_no_common_roots(z:ℂ)
    (P:levelOneSquareQuartic rationalSquareY z=0)
    (Q:levelOneSquareSecondaryPolynomial rationalSquareY z rationalSquareR=0):False:=by
  have A:=rational_universal_quartic z
  rw [P,mul_zero] at A
  have C:((-9-3*I)/5:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.sub_re] at E
  have p: rationalSquareQuartic z=0:=(mul_eq_zero.mp A.symm).resolve_left C
  have B:rationalSquareFactorB z≠0:=by
    intro H
    have T:z=(4-3*I)/5:=sub_eq_zero.mp H
    rw [T] at p
    exact rational_quartic_nonzero_at_B p
  have D:=rational_universal_secondary z
  rw [Q,mul_zero] at D
  have C':((-2-2*I)/7:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.sub_re] at E
  have q:rationalSquareQuintic z=0:=(mul_eq_zero.mp D.symm).resolve_left (mul_ne_zero C' B)
  have V:=rational_square_bezout_identity z
  rw [p,q,mul_zero,mul_zero,add_zero] at V
  norm_num at V

theorem rational_swap_universal_no_common_roots(z:ℂ)
    (P:levelOneSquareQuartic rationalSquareSwapY z=0)
    (Q:levelOneSquareSecondaryPolynomial rationalSquareSwapY z rationalSquareR=0):False:=by
  have A:=rational_swap_universal_quartic z
  rw [P,mul_zero] at A
  have C:((-27+39*I)/25:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have p:rationalSwapQuartic z=0:=(mul_eq_zero.mp A.symm).resolve_left C
  have B:rationalSquareFactorB z≠0:=by
    intro H
    have T:z=(4-3*I)/5:=sub_eq_zero.mp H
    rw [T] at p
    exact rational_swap_quartic_nonzero_at_B p
  have D:=rational_swap_universal_secondary z
  rw [Q,mul_zero] at D
  have C':((-44+8*I)/175:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have q:rationalSwapQuintic z=0:=(mul_eq_zero.mp D.symm).resolve_left (mul_ne_zero C' B)
  have V:=rational_square_swap_bezout_identity z
  rw [p,q,mul_zero,mul_zero,add_zero] at V
  norm_num at V

#print axioms rational_universal_no_common_roots
#print axioms rational_swap_universal_no_common_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
