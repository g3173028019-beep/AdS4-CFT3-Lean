import AdS4CFT3.TwistedABJMRankThreeSquareRationalSwapFactors
/-! # Physical divisor cancellation and Bezout for the second orientation
Every factor removed from the second oriented square equations
is again a particular forbidden physical matter divisor.
The remaining quartic/quintic pair has an explicit exact
Gaussian-integer Bezout identity. This is the independent
exclusion certificate for the second inequivalent orientation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem rational_square_swap_excluded_factors {z:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareSwapY z rationalSquareR):
    rationalSquareFactorA z≠0∧rationalSquareFactorB z≠0∧
      rationalSwapFactorC z≠0∧rationalSquareFactorD z≠0∧rationalSwapFactorE z≠0:=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro E
    have T:z=I:=sub_eq_zero.mp E
    have R:=H.2.2.1.2
    apply R
    rw [T]
    simp [denominator,rationalSquareSwapY,orientDoublets,rationalSquareY]
  · intro E
    have T:z=(4-3*I)/5:=sub_eq_zero.mp E
    have R:=H.2.2.1.1
    apply R
    rw [T,numerator]
    have F:1-rationalSquareSwapY 2*((4-3*I)/5)=0:=by
      apply Complex.ext <;> norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,
        Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    rw [F,zero_mul]
  · intro E
    have T:z=(-3+4*I)/5:=by
      change z+(3-4*I)/5=0 at E
      linear_combination E
    have R:regularEdge rationalSquareSwapY (z*rationalSquareSwapY 2) rationalSquareR:=
      regular_homogeneous_edge (mul_ne_zero H.1 (rational_square_swap_nonzero 2)) H.2.2.2.2.1
    apply R.2
    rw [T,edgeDen]
    have F:rationalSquareSwapY 0*(((-3+4*I)/5)*rationalSquareSwapY 2)-rationalSquareR=0:=by
      apply Complex.ext <;> norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,rationalSquareR,
        Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    rw [F,zero_mul]
  · intro E
    have T:z=rationalSquareR:=by
      change z+(4+3*I)/5=0 at E
      unfold rationalSquareR
      linear_combination E
    have R:regularEdge rationalSquareSwapY (z*rationalSquareSwapY 2) rationalSquareR:=
      regular_homogeneous_edge (mul_ne_zero H.1 (rational_square_swap_nonzero 2)) H.2.2.2.2.1
    apply R.1
    rw [T,edgeNum]
    ring
  · intro E
    have T:z=-(3+4*I)/5:=by
      change z+(3+4*I)/5=0 at E
      linear_combination E
    have R:=H.2.2.2.1.1
    apply R
    rw [T,numerator]
    have F:1-rationalSquareSwapY 2*((-(3+4*I)/5)*rationalSquareSwapY 0*rationalSquareSwapY 2)=0:=by
      apply Complex.ext <;> norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,
        Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    rw [F,zero_mul]

theorem rational_square_swap_physical_common_roots {z:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareSwapY z rationalSquareR)
    (P:(rankThreeExteriorFractions 1 1 rationalSquareSwapY z rationalSquareR).firstPolynomialValue=0)
    (Q:(rankThreeExteriorFractions 1 1 rationalSquareSwapY z rationalSquareR).secondPolynomialValue
      (squareFlavorK rationalSquareSwapY)=0):
    rationalSwapQuartic z=0∧rationalSwapQuintic z=0:=by
  obtain ⟨a,b,c,d,e⟩:=rational_square_swap_excluded_factors H
  have C1:((3+9*I)/5:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have C2:((-4-8*I)/35:ℂ)≠0:=by
    intro H;have E:=congrArg Complex.re H
    norm_num [Complex.div_re,Complex.mul_re,Complex.normSq_apply,Complex.add_re,Complex.sub_re] at E
  have A:=rational_square_swap_first_factor z
  have B:=rational_square_swap_second_factor z
  rw [P,mul_zero] at A
  rw [Q,mul_zero] at B
  exact ⟨(mul_eq_zero.mp A.symm).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero C1 a) b) c) d),
    (mul_eq_zero.mp B.symm).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero C2 a)
      (pow_ne_zero _ b)) e)⟩

def rationalSwapBezoutU(z:ℂ):ℂ:=
  (-10580273494646804+18160129915677988*I)*z^4+
    (-69568975731612888+206543960744048138*I)*z^3+
    (346902612037841370-33008745066302880*I)*z^2+
    (253278728848305000+325448305317971814*I)*z+
    89624818866028250-167910518971898164*I
def rationalSwapBezoutV(z:ℂ):ℂ:=
  (39676025604925515-68100487183792455*I)*z^3+
    (105905712567104373+129728390186516233*I)*z^2+
    (49411920140141853-153181601286469617*I)*z+
    267596365788091387+79326788917636311*I

theorem rational_square_swap_bezout_identity(z:ℂ):
    rationalSwapBezoutU z*rationalSwapQuartic z+
      rationalSwapBezoutV z*rationalSwapQuintic z=53935990823816908800:=by
  unfold rationalSwapBezoutU rationalSwapBezoutV rationalSwapQuartic rationalSwapQuintic
  ring_nf
  simp only [I_sq]
  ring

theorem rational_square_swap_no_physical_reduced_root {z r:ℂ}
    (H:rankThreeAdmissibleRatios rationalSquareSwapY z r)
    (T:1^3*(rationalSquareSwapY 0*rationalSquareSwapY 1)^1*r^1=1)
    (P:rankThreeReducedA rationalSquareSwapY z*rankThreeReducedB 1 rationalSquareSwapY z=
      rankThreeReducedC 1 1 rationalSquareSwapY z r*rankThreeReducedD 1 1 rationalSquareSwapY z r)
    (Q:rankThreeReducedScale 1 1 rationalSquareSwapY z r*
      (rankThreeReducedC 1 1 rationalSquareSwapY z r-rankThreeReducedB 1 rationalSquareSwapY z)=
      squareFlavorK rationalSquareSwapY*rankThreeReducedB 1 rationalSquareSwapY z*
        (rankThreeReducedA rationalSquareSwapY z-rankThreeReducedC 1 1 rationalSquareSwapY z r)):False:=by
  have E:=rational_square_swap_ratio_power T
  subst r
  obtain ⟨A,B⟩:=original_rank_three_square_reduced_equations_clear 1 1 rational_square_swap_nonzero H P Q
  obtain ⟨C,D⟩:=rational_square_swap_physical_common_roots H A B
  have W:=rational_square_swap_bezout_identity z
  rw [C,D,mul_zero,mul_zero,add_zero] at W
  norm_num at W

#print axioms rational_square_swap_bezout_identity
#print axioms rational_square_swap_no_physical_reduced_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
