import AdS4CFT3.TwistedABJMRankThreeSquareRationalFactors
import AdS4CFT3.TwistedABJMPhysicalDoubletOrientation
/-! # The second inequivalent square orientation at the rational physical point
Exchange only the two denominator flavors. The true matter ratio
and exterior degree-one root are unchanged, but the assignment
of the two denominator edges changes the compressed square
equations. Their second exact factorization is given here;
it is not inferred from the first orientation or from a
numerical root coincidence. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def rationalSquareSwapY:Flavors:=orientDoublets rationalSquareY true false

theorem rational_square_swap_nonzero:∀a,rationalSquareSwapY a≠0:=by
  intro a;fin_cases a
  · exact rational_square_nonzero 1
  · exact rational_square_nonzero 0
  · exact rational_square_nonzero 2
  · exact rational_square_nonzero 3
theorem rational_square_swap_balanced:balanced rationalSquareSwapY:=
  orientDoublets_balanced rational_square_balanced true false
theorem rational_square_swap_ratio_power {r:ℂ}
    (H:1^3*(rationalSquareSwapY 0*rationalSquareSwapY 1)^1*r^1=1):r=rationalSquareR:=by
  apply rational_square_ratio_power
  change 1^3*(rationalSquareY 1*rationalSquareY 0)^1*r^1=1 at H
  rw [mul_comm (rationalSquareY 1)] at H
  exact H

theorem rational_square_swap_factor_inverse:
    (rationalSquareSwapY 0*rationalSquareSwapY 2)⁻¹=-I:=by
  apply Complex.ext <;> norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,
    Complex.inv_re,Complex.inv_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.div_re,Complex.div_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
theorem rational_square_swap_numerator_inverse:
    (rationalSquareSwapY 2)⁻¹=(4-3*I)/5:=rational_square_numerator_inverse
theorem rational_square_swap_matter_exterior:matter rationalSquareSwapY rationalSquareR=2/7:=by
  rw [rationalSquareSwapY,orientDoublets_matter,rational_square_matter_exterior]
theorem rational_square_swap_K:squareFlavorK rationalSquareSwapY=-3:=by
  apply Complex.ext <;> norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY,squareFlavorK,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]

def rationalSwapQuartic(z:ℂ):ℂ:=
  75*z^4+(-79+77*I)*z^3+(273+51*I)*z^2+(-73+19*I)*z+60+45*I
def rationalSwapQuintic(z:ℂ):ℂ:=
  20*z^5+(197-61*I)*z^4+(-306-432*I)*z^3+
    (-96+138*I)*z^2+(-26-72*I)*z+147-21*I
def rationalSwapFactorC(z:ℂ):ℂ:=z+(3-4*I)/5
def rationalSwapFactorE(z:ℂ):ℂ:=z+(3+4*I)/5

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem rational_square_swap_first_factor(z:ℂ):
    75*(rankThreeExteriorFractions 1 1 rationalSquareSwapY z rationalSquareR).firstPolynomialValue=
      ((3+9*I)/5)*rationalSquareFactorA z*rationalSquareFactorB z*
        rationalSwapFactorC z*rationalSquareFactorD z*rationalSwapQuartic z:=by
  simp only [ExteriorFractions.firstPolynomialValue,rankThreeExteriorFractions,pow_one,one_mul,
    rational_square_swap_factor_inverse,rational_square_swap_numerator_inverse,squareHomNum,edgeNum,edgeDen,
    rationalSquareFactorA,rationalSquareFactorB,rationalSwapFactorC,rationalSquareFactorD,
    rationalSwapQuartic,rationalSquareR]
  norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem rational_square_swap_second_factor(z:ℂ):
    20*(rankThreeExteriorFractions 1 1 rationalSquareSwapY z rationalSquareR).secondPolynomialValue
      (squareFlavorK rationalSquareSwapY)=
      ((-4-8*I)/35)*rationalSquareFactorA z*(rationalSquareFactorB z)^2*
        rationalSwapFactorE z*rationalSwapQuintic z:=by
  simp only [ExteriorFractions.secondPolynomialValue,rankThreeExteriorFractions]
  rw [rational_square_swap_K,rational_square_swap_matter_exterior]
  simp only [pow_one,one_mul,rational_square_swap_factor_inverse,rational_square_swap_numerator_inverse,
    squareHomNum,edgeNum,edgeDen,rationalSquareFactorA,rationalSquareFactorB,
    rationalSwapFactorE,rationalSwapQuintic,rationalSquareR]
  norm_num [rationalSquareSwapY,orientDoublets,rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

#print axioms rational_square_swap_first_factor
#print axioms rational_square_swap_second_factor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
