import AdS4CFT3.TwistedABJMRankThreeSquareRationalPhysicalPoint
/-! # Exact factorization of the two actual cleared square equations
For the rational unit-chemical sample the two cleared polynomials
of degrees eight and nine factor into excluded physical divisor
factors and a quartic/quintic pair. The coefficient arithmetic is
proved over the complex numbers using I²=-1, without numerical
root approximations. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem imaginary_power_reduction(n:ℕ):
    I^n=if n%4=0 then 1 else if n%4=1 then I else if n%4=2 then -1 else -I:=by
  have F:I^4=1:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,I_sq];norm_num
  have H:n%4<4:=Nat.mod_lt _ (by decide)
  calc
    I^n=I^(n%4+4*(n/4)):=congrArg (fun m:ℕ=>I^m) (Nat.mod_add_div n 4).symm
    _=I^(n%4):=by rw [pow_add,pow_mul,F,one_pow,mul_one]
    _=_:=by
      interval_cases h:n%4 <;> norm_num [I_sq]
      all_goals (rw [pow_succ,I_sq];ring)

def rationalSquareQuartic(z:ℂ):ℂ:=
  75*z^4+(79+77*I)*z^3+(273-51*I)*z^2+(73+19*I)*z+60-45*I
def rationalSquareQuintic(z:ℂ):ℂ:=
  250*z^5+(445+1160*I)*z^4+(4023+1389*I)*z^3+
    (801+93*I)*z^2+(2111+123*I)*z+210+1155*I

def rationalSquareFactorA(z:ℂ):ℂ:=z-I
def rationalSquareFactorB(z:ℂ):ℂ:=z-(4-3*I)/5
def rationalSquareFactorC(z:ℂ):ℂ:=z-(3+4*I)/5
def rationalSquareFactorD(z:ℂ):ℂ:=z+(4+3*I)/5
def rationalSquareFactorE(z:ℂ):ℂ:=z+(24+7*I)/25

set_option maxHeartbeats 800000 in
theorem rational_square_first_factor(z:ℂ):
    75*(rankThreeExteriorFractions 1 1 rationalSquareY z rationalSquareR).firstPolynomialValue=
      ((-3+9*I)/5)*rationalSquareFactorA z*rationalSquareFactorB z*
        rationalSquareFactorC z*rationalSquareFactorD z*rationalSquareQuartic z:=by
  simp only [ExteriorFractions.firstPolynomialValue,rankThreeExteriorFractions,pow_one,one_mul,
    rational_square_factor_inverse,rational_square_numerator_inverse,squareHomNum,edgeNum,edgeDen,
    rationalSquareFactorA,rationalSquareFactorB,rationalSquareFactorC,rationalSquareFactorD,
    rationalSquareQuartic,rationalSquareR]
  norm_num [rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem rational_square_second_factor(z:ℂ):
    250*(rankThreeExteriorFractions 1 1 rationalSquareY z rationalSquareR).secondPolynomialValue
      (squareFlavorK rationalSquareY)=
      ((1726+382*I)/4375)*(rationalSquareFactorB z)^2*rationalSquareFactorC z*
        rationalSquareFactorE z*rationalSquareQuintic z:=by
  simp only [ExteriorFractions.secondPolynomialValue,rankThreeExteriorFractions]
  rw [rational_square_K,rational_square_matter_exterior]
  simp only [pow_one,one_mul, rational_square_factor_inverse,rational_square_numerator_inverse,
    squareHomNum,edgeNum,edgeDen,
    rationalSquareFactorB,rationalSquareFactorC,rationalSquareFactorE,
    rationalSquareQuintic,rationalSquareR]
  norm_num [rationalSquareY]
  ring_nf
  simp only [imaginary_power_reduction]
  norm_num
  ring

#print axioms rational_square_first_factor
#print axioms rational_square_second_factor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
