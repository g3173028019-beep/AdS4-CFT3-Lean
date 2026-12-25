import AdS4CFT3.TwistedABJMSymmetricPointCollisionPolynomials
/-! # Exact Gaussian-integer collision Bezout identities at equal angles
The two degree-five tests have no common complex root at the
symmetric physical chemical point. These are explicit exact
Bezout witnesses with denominator cleared (7072), verified
by ring normalization modulo I²=-1. No approximate root
matching or numerical noncoincidence is assumed. This rules
out regular repeated-root quotient zeros at that chemical
point, not radial escape on its resonant parameter locus. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Polynomial

set_option maxHeartbeats 500000 in
theorem symmetric_lower_scalar_bezout(r:ℂ):
    (-10885*I*r^4 + 7247*I*r^3 + 41797*I*r^2 - 33675*I*r - 8774*I - 1125*r^4 + 37522*r^3 + 54155*r^2 - 20630*r - 28296)*(r*(1-I*r)^4-(r-I)^4)+
      (2177*I*r^4 - 834*I*r^3 - 13710*I*r^2 + 7564*I*r + 4387*I + 225*r^4 - 9201*r^3 - 11779*r^2 + 10247*r + 10612)*(r*((1-I*r)^4-4*I*r*(1-I*r)^3-4*(r-I)^3)-2*(r-I)^4)=7072:=by
  linear_combination (3077*I^3*r^8 - 26753*I^3*r^7 + 4145*I^3*r^6 + 13161*I^3*r^5 + 6531*I^3*r^4 - 5579*I^3*r^3 - 14377*I^3*r^2 + 18547*I^3*r + 225*I^2*r^8 - 20384*I^2*r^7 + 82777*I^2*r^6 + 21024*I^2*r^5 - 15441*I^2*r^4 - 16452*I^2*r^3 - 74529*I^2*r^2 + 17684*I^2*r + 7072*I^2 - 2177*I*r^8 - 2243*I*r^7 + 9231*I*r^6 - 115857*I*r^5 - 11103*I*r^4 + 127687*I*r^3 + 2177*I*r^2 - 4387*I*r - 225*r^8 + 17684*r^7 + 16519*r^6 - 41752*r^5 - 7055*r^4 + 42376*r^3 - 10383*r^2 - 17684*r - 7072)*Complex.I_sq

theorem symmetric_lower_no_common_root(r:ℂ)
    (P:(lowerCollisionRowPolynomial 1 1 symmetricChemical 1).eval r=0)
    (Q:(lowerCollisionSlopePolynomial 1 1 symmetricChemical 1).eval r=0):False:=by
  rw [symmetric_lower_row_eval] at P
  rw [symmetric_lower_slope_eval] at Q
  have B:=symmetric_lower_scalar_bezout r
  rw [P,Q,mul_zero,mul_zero,add_zero] at B
  norm_num at B

set_option maxHeartbeats 500000 in
theorem symmetric_upper_scalar_bezout(r:ℂ):
    (10885*I*r^4 - 7247*I*r^3 - 41797*I*r^2 + 33675*I*r + 8774*I - 1125*r^4 + 37522*r^3 + 54155*r^2 - 20630*r - 28296)*(r*(r-I)^4-(1-I*r)^4)+
      (-2177*I*r^4 + 834*I*r^3 + 13710*I*r^2 - 7564*I*r - 4387*I + 225*r^4 - 9201*r^3 - 11779*r^2 + 10247*r + 10612)*(r*((r-I)^4+4*r*(r-I)^3+4*I*(1-I*r)^3)-2*(1-I*r)^4)=7072:=by
  linear_combination (2177*I^3*r^8 + 2243*I^3*r^7 - 40463*I^3*r^6 + 20417*I^3*r^5 + 11135*I^3*r^4 - 28087*I^3*r^3 + 26111*I^3*r^2 + 4387*I^3*r - 225*I^2*r^8 + 17684*I^2*r^7 - 21913*I^2*r^6 + 87576*I^2*r^5 + 33873*I^2*r^4 - 84456*I^2*r^3 - 10383*I^2*r^2 - 17684*I^2*r - 2177*I*r^8 + 23881*I*r^7 - 32301*I*r^6 - 96393*I*r^5 - 23463*I*r^4 + 80851*I*r^3 + 54821*I*r^2 - 4387*I*r - 8483*r^8 - 4740*r^7 + 30605*r^6 + 24764*r^5 + 675*r^4 - 19120*r^3 - 30597*r^2 + 136*r)*Complex.I_sq

theorem symmetric_upper_no_common_root(r:ℂ)
    (P:(upperCollisionRowPolynomial 1 1 symmetricChemical 1).eval r=0)
    (Q:(upperCollisionSlopePolynomial 1 1 symmetricChemical 1).eval r=0):False:=by
  rw [symmetric_upper_row_eval] at P
  rw [symmetric_upper_slope_eval] at Q
  have B:=symmetric_upper_scalar_bezout r
  rw [P,Q,mul_zero,mul_zero,add_zero] at B
  norm_num at B

#print axioms symmetric_lower_no_common_root
#print axioms symmetric_upper_no_common_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
