import AdS4CFT3.TwistedABJMReducedCollisionCertificate
/-! # Symmetric four-flavor principal-point collision polynomials
At k=1, τ=1 all four fugacities are I (the equal positive
chemical angles). The allowed product ζ is exactly one.
The scalar repeated-root diagnostic reduces to two explicitly
conjugate degree-five polynomial pairs. Here the polynomial
formulas are derived directly from the true cleared physical
matter products, prior to any coprimality calculation. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Polynomial Complex

def symmetricChemical:Flavors:=fun _=>I

theorem symmetric_lower_collision_den:
    lowerCollisionRowDen symmetricChemical 1=(X-C I)^4:=by
  unfold lowerCollisionRowDen inverseNumPolynomial ratioDenPolynomial symmetricChemical
  simp only [mul_one]
  ring <;> simp
theorem symmetric_upper_collision_den:
    upperCollisionRowDen symmetricChemical 1=(1-C I*X)^4:=by
  unfold upperCollisionRowDen ratioNumPolynomial inverseDenPolynomial symmetricChemical
  simp only [C_1]
  ring <;> simp

theorem symmetric_lower_collision_row:
    lowerCollisionRowPolynomial 1 1 symmetricChemical 1=
      X*(1-C I*X)^4-(X-C I)^4:=by
  rw [lowerCollisionRowPolynomial,symmetric_lower_collision_den,symmetric_upper_collision_den]
  simp
theorem symmetric_upper_collision_row:
    upperCollisionRowPolynomial 1 1 symmetricChemical 1=
      X*(X-C I)^4-(1-C I*X)^4:=by
  rw [upperCollisionRowPolynomial,symmetric_lower_collision_den,symmetric_upper_collision_den]
  simp

theorem symmetric_lower_row_eval(r:ℂ):
    (lowerCollisionRowPolynomial 1 1 symmetricChemical 1).eval r=
      r*(1-I*r)^4-(r-I)^4:=by
  rw [symmetric_lower_collision_row];simp
theorem symmetric_upper_row_eval(r:ℂ):
    (upperCollisionRowPolynomial 1 1 symmetricChemical 1).eval r=
      r*(r-I)^4-(1-I*r)^4:=by
  rw [symmetric_upper_collision_row];simp

theorem symmetric_lower_slope_eval(r:ℂ):
    (lowerCollisionSlopePolynomial 1 1 symmetricChemical 1).eval r=
      r*((1-I*r)^4-4*I*r*(1-I*r)^3-4*(r-I)^3)-2*(r-I)^4:=by
  rw [lowerCollisionSlopePolynomial,symmetric_lower_collision_row,symmetric_lower_collision_den]
  simp [derivative_sub,derivative_mul,derivative_pow]
  ring <;> simp
theorem symmetric_upper_slope_eval(r:ℂ):
    (upperCollisionSlopePolynomial 1 1 symmetricChemical 1).eval r=
      r*((r-I)^4+4*r*(r-I)^3+4*I*(1-I*r)^3)-2*(1-I*r)^4:=by
  rw [upperCollisionSlopePolynomial,symmetric_upper_collision_row,symmetric_upper_collision_den]
  simp [derivative_sub,derivative_mul,derivative_pow]
  ring <;> simp

#print axioms symmetric_lower_slope_eval
#print axioms symmetric_upper_slope_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
