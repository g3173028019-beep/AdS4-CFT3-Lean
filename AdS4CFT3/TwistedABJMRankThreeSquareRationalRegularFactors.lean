import AdS4CFT3.TwistedABJMRankThreeSquareRationalFactors
/-! # All canceled sample factors are genuine excluded matter divisors
The factors removed from either actual sample polynomial cannot
vanish at a physical admissible reduced ratio. Each obstruction is
a particular zero or pole of one of the actual five exterior
matter links, not a numerical or algebraic convenience.
Thus the remaining quartic and quintic must both vanish if a
physical isolated square exists at this sample. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem rational_square_excluded_factors {z:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareY z rationalSquareR):
    rationalSquareFactorA z≠0∧rationalSquareFactorB z≠0∧
      rationalSquareFactorC z≠0∧rationalSquareFactorD z≠0∧rationalSquareFactorE z≠0:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro E
    have T:z=I:=sub_eq_zero.mp E
    have R:=H.2.2.1.2
    apply R
    rw [T]
    simp [denominator,rationalSquareY]
  · intro E
    have T:z=(4-3*I)/5:=sub_eq_zero.mp E
    have R:=H.2.2.1.1
    apply R
    rw [T,numerator]
    have F:1-rationalSquareY 2*((4-3*I)/5)=0:=by
      apply Complex.ext <;> norm_num [rationalSquareY,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im]
    rw [F,zero_mul]
  · intro E
    have T:z=(3+4*I)/5:=sub_eq_zero.mp E
    have R:=H.2.2.1.2
    apply R
    rw [T]
    simp [denominator,rationalSquareY]
  · intro E
    have T:z=rationalSquareR:=by
      change z+(4+3*I)/5=0 at E
      unfold rationalSquareR
      linear_combination E
    have R:regularEdge rationalSquareY (z*rationalSquareY 2) rationalSquareR:=
      regular_homogeneous_edge (mul_ne_zero H.1 (rational_square_nonzero 2)) H.2.2.2.2.1
    apply R.1
    rw [T,edgeNum]
    ring
  · intro E
    have T:z=-(24+7*I)/25:=by
      change z+(24+7*I)/25=0 at E
      linear_combination E
    have R:=H.2.2.2.1.1
    apply R
    rw [T,numerator]
    have F:1-rationalSquareY 2*((-(24+7*I)/25)*rationalSquareY 0*rationalSquareY 2)=0:=by
      apply Complex.ext <;> norm_num [rationalSquareY,Complex.mul_re,Complex.mul_im,
        Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im]
    rw [F,zero_mul]

theorem rational_square_physical_common_quartic_quintic_roots {z:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareY z rationalSquareR)
    (P:(rankThreeExteriorFractions 1 1 rationalSquareY z rationalSquareR).firstPolynomialValue=0)
    (Q:(rankThreeExteriorFractions 1 1 rationalSquareY z rationalSquareR).secondPolynomialValue
      (squareFlavorK rationalSquareY)=0):
    rationalSquareQuartic z=0∧rationalSquareQuintic z=0:=by
  obtain ⟨a,b,c,d,e⟩:=rational_square_excluded_factors H
  have C1:((-3+9*I)/5:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have C2:((1726+382*I)/4375:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have A:=rational_square_first_factor z
  have B:=rational_square_second_factor z
  rw [P,mul_zero] at A
  rw [Q,mul_zero] at B
  exact ⟨(mul_eq_zero.mp A.symm).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero C1 a) b) c) d),
    (mul_eq_zero.mp B.symm).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero C2
      (pow_ne_zero _ b)) c) e)⟩

#print axioms rational_square_physical_common_quartic_quintic_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
