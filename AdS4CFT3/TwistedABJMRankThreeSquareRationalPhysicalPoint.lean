import AdS4CFT3.TwistedABJMRankThreeSquareClearedEquations
/-! # An exact rational unit-circle chemical point
Take the actual four fugacities i,(3+4i)/5,(4+3i)/5,-1.
All are on the unit circle; their principal angles lie in the
positive balanced chamber (the principal angle parametrization
is established separately). The isolated square exterior ratio
at k=1 and τ=1 is fixed to the rational value -(4+3i)/5.
All constants in the genuine reduced polynomial equations can
therefore be handled over Gaussian rational coefficients. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rationalSquareY:Flavors:=![I,(3+4*I)/5,(4+3*I)/5,-1]
def rationalSquareR:ℂ:=-(4+3*I)/5

theorem rational_square_nonzero(a:Fin 4):rationalSquareY a≠0:=by
  fin_cases a
  · exact I_ne_zero
  · intro E
    have H:=congrArg Complex.re E
    norm_num [rationalSquareY,Complex.div_re,Complex.normSq_apply,Complex.add_re,Complex.mul_re] at H
  · intro E
    have H:=congrArg Complex.re E
    norm_num [rationalSquareY,Complex.div_re,Complex.normSq_apply,Complex.add_re,Complex.mul_re] at H
  · norm_num [rationalSquareY]

theorem rational_square_Y_unit(a:Fin 4):‖rationalSquareY a‖=1:=by
  have E:Complex.normSq (rationalSquareY a)=1:=by
    fin_cases a <;> norm_num [rationalSquareY,Complex.normSq_apply,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  rw [Complex.norm_def,E,Real.sqrt_one]

theorem rational_square_balanced:balanced rationalSquareY:=by
  rw [balanced,Fin.prod_univ_four]
  apply Complex.ext <;> norm_num [rationalSquareY,Complex.mul_re,Complex.mul_im,Complex.div_re,
    Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im]

theorem rational_square_ratio_power {r:ℂ}
    (H:1^3*(rationalSquareY 0*rationalSquareY 1)^1*r^1=1):r=rationalSquareR:=by
  have E:(rationalSquareY 0*rationalSquareY 1)*rationalSquareR=1:=by
    apply Complex.ext <;> norm_num [rationalSquareY,rationalSquareR,Complex.mul_re,
      Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  apply mul_left_cancel₀ (mul_ne_zero (rational_square_nonzero 0) (rational_square_nonzero 1))
  simpa only [one_pow,one_mul,pow_one] using H.trans E.symm

theorem rational_square_factor_inverse:
    (rationalSquareY 0*rationalSquareY 2)⁻¹=(-3-4*I)/5:=by
  apply Complex.ext <;> norm_num [rationalSquareY,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]

theorem rational_square_numerator_inverse:
    (rationalSquareY 2)⁻¹=(4-3*I)/5:=by
  apply Complex.ext <;> norm_num [rationalSquareY,Complex.inv_re,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]

theorem rational_square_matter_exterior:matter rationalSquareY rationalSquareR=2/7:=by
  apply Complex.ext <;> norm_num [rationalSquareY,rationalSquareR,matter,numerator,denominator,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]

theorem rational_square_K:squareFlavorK rationalSquareY=3:=by
  apply Complex.ext <;> norm_num [rationalSquareY,squareFlavorK,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im]

#print axioms rational_square_balanced
#print axioms rational_square_matter_exterior
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
