import AdS4CFT3.TwistedABJMReducedCollisionSlopeTest
/-! # Joint chemical continuity of the two actual scalar collision tests
At k=1, τ=1 and the forced product ζ=1, both cleared row
polynomials and both distinguished slope polynomials evaluate
as finite polynomial expressions jointly in all four complex
chemical fugacities and the actual ratio r. This is the
regular continuity required to turn an exact noncoincidence
fixture into a neighborhood free of common-root candidates. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Complex

theorem lower_ratio_collision_row_continuous:
    Continuous (fun (p : Flavors × ℂ) =>(lowerCollisionRowPolynomial 1 1 p.1 1).eval p.2):=by
  unfold lowerCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen
    inverseNumPolynomial inverseDenPolynomial ratioNumPolynomial ratioDenPolynomial
  simp only [eval_mul,eval_sub,eval_pow,eval_C,eval_X,eval_one]
  fun_prop

theorem upper_ratio_collision_row_continuous:
    Continuous (fun (p : Flavors × ℂ) =>(upperCollisionRowPolynomial 1 1 p.1 1).eval p.2):=by
  unfold upperCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen
    inverseNumPolynomial inverseDenPolynomial ratioNumPolynomial ratioDenPolynomial
  simp only [eval_mul,eval_sub,eval_pow,eval_C,eval_X,eval_one]
  fun_prop

theorem lower_ratio_collision_slope_continuous:
    Continuous (fun (p : Flavors × ℂ) =>(lowerCollisionSlopePolynomial 1 1 p.1 1).eval p.2):=by
  unfold lowerCollisionSlopePolynomial lowerCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen
    inverseNumPolynomial inverseDenPolynomial ratioNumPolynomial ratioDenPolynomial
  simp only [pow_one,derivative_sub,derivative_mul,derivative_C,derivative_one,derivative_X,
    eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one,eval_zero]
  fun_prop

theorem upper_ratio_collision_slope_continuous:
    Continuous (fun (p : Flavors × ℂ) =>(upperCollisionSlopePolynomial 1 1 p.1 1).eval p.2):=by
  unfold upperCollisionSlopePolynomial upperCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen
    inverseNumPolynomial inverseDenPolynomial ratioNumPolynomial ratioDenPolynomial
  simp only [pow_one,derivative_sub,derivative_mul,derivative_C,derivative_one,derivative_X,
    eval_mul,eval_add,eval_sub,eval_C,eval_X,eval_one,eval_zero]
  fun_prop

#print axioms lower_ratio_collision_slope_continuous
#print axioms upper_ratio_collision_slope_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
