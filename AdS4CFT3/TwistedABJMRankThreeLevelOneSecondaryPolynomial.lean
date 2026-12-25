import AdS4CFT3.TwistedABJMRankThreeLevelOneQuartic
/-! # A second universally canceled polynomial at k=τ=1
The actual scale factor is S=z(Y₀Y₂)M(r)AB. Since B is a
genuine nonzero exterior row factor, the second cyclic equation
reduces to z(Y₀Y₂)M(r)A(C-B)=K(A-C). Clearing the remaining
true denominators and canceling the common regular factor
1-Y₂z gives another polynomial in z. Thus the universal
quartic and this polynomial have a common root at any
genuine isolated square across the balanced principal chamber.
The cancellation is valid independently of the rational fixture. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

def levelOneSquareAN(Y:Flavors)(z:ℂ):ℂ:=
  Y 0*Y 1*(1-Y 2*z)*(1-Y 3*z)
def levelOneSquareAD(Y:Flavors)(z:ℂ):ℂ:=
  (Y 0-z)*(Y 1-z)
def levelOneSquareBN(Y:Flavors)(z:ℂ):ℂ:=
  (Y 0*Y 2)⁻¹*(1-Y 0*(Y 2)^2*z)*(Y 1-z)
def levelOneSquareBD(Y:Flavors)(z:ℂ):ℂ:=
  (1-Y 2*z)*(Y 1-Y 0*Y 2*z)
def levelOneSquareCN(Y:Flavors)(z:ℂ):ℂ:=
  Y 0*Y 1*(Y 2)⁻¹*(z-Y 2*Y 3)*(z-(Y 3)^2)
def levelOneSquareCD(Y:Flavors)(z:ℂ):ℂ:=
  (Y 0*z-Y 3)*(Y 1*z-Y 3)

def levelOneSquareSecondaryPolynomial(Y:Flavors)(z r:ℂ):ℂ:=
  z*(Y 0*Y 2)*matter Y r*Y 0*Y 1*(1-Y 3*z)*
    (levelOneSquareCN Y z*levelOneSquareBD Y z-levelOneSquareBN Y z*levelOneSquareCD Y z)-
    squareFlavorK Y*(Y 1-Y 0*Y 2*z)*
      (levelOneSquareAN Y z*levelOneSquareCD Y z-levelOneSquareCN Y z*levelOneSquareAD Y z)

theorem level_one_scale_AB(k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(z r:ℂ):
    rankThreeReducedScale k τ Y z r=
      τ*z^k*(Y 0*Y 2)^k*matter Y r*rankThreeReducedA Y z*rankThreeReducedB k Y z:=by
  unfold rankThreeReducedScale rankThreeReducedA rankThreeReducedB
  have H:(Y 0*Y 2)^k*((Y 0*Y 2)⁻¹)^k=1:=by
    rw [←mul_pow,mul_inv_cancel₀ (mul_ne_zero (ny 0) (ny 2)),one_pow]
  linear_combination -τ*z^k*matter Y r*matter Y z*matter Y (z*Y 0*Y 2)*H

theorem level_one_secondary_cancel_B {Y:Flavors}(ny:∀a,Y a≠0)
    {z r:ℂ}(H:rankThreeAdmissibleRatios Y z r)
    (Q:rankThreeReducedScale 1 1 Y z r*
      (rankThreeReducedC 1 1 Y z r-rankThreeReducedB 1 Y z)=
      squareFlavorK Y*rankThreeReducedB 1 Y z*
        (rankThreeReducedA Y z-rankThreeReducedC 1 1 Y z r)):
    z*(Y 0*Y 2)*matter Y r*rankThreeReducedA Y z*
      (rankThreeReducedC 1 1 Y z r-rankThreeReducedB 1 Y z)=
      squareFlavorK Y*(rankThreeReducedA Y z-rankThreeReducedC 1 1 Y z r):=by
  have nB:rankThreeReducedB 1 Y z≠0:=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero (ny 0) (ny 2))))
      (torus_matter_nz Y _ H.2.2.2.1 ny)
  rw [level_one_scale_AB 1 1 ny] at Q
  simp only [one_mul,pow_one] at Q
  apply mul_left_cancel₀ nB
  linear_combination Q

theorem level_one_actual_secondary_polynomial_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(Bal:balanced Y){z r:ℂ}
    (H:rankThreeAdmissibleRatios Y z r)(T:1^3*(Y 0*Y 1)^1*r^1=1)
    (Q:rankThreeReducedScale 1 1 Y z r*
      (rankThreeReducedC 1 1 Y z r-rankThreeReducedB 1 Y z)=
      squareFlavorK Y*rankThreeReducedB 1 Y z*
        (rankThreeReducedA Y z-rankThreeReducedC 1 1 Y z r)):
    levelOneSquareSecondaryPolynomial Y z r=0:=by
  have R:=level_one_secondary_cancel_B ny H Q
  have A:=regular_reduced_row_A_ne H
  have B:=level_one_B_den_nonzero H
  obtain ⟨C,D,_,_⟩:=level_one_inverse_den_nonzero ny Bal H T
  have A':rankThreeReducedA Y z=levelOneSquareAN Y z/levelOneSquareAD Y z:=by
    unfold rankThreeReducedA matter numerator denominator levelOneSquareAN levelOneSquareAD
    rw [mul_div_assoc];ring
  have B':rankThreeReducedB 1 Y z=levelOneSquareBN Y z/levelOneSquareBD Y z:=
    level_one_cancelled_B_value ny Bal H
  have C':rankThreeReducedC 1 1 Y z r=levelOneSquareCN Y z/levelOneSquareCD Y z:=
    (level_one_cancelled_inverse_rows ny Bal H T).1
  have dA:levelOneSquareAD Y z≠0:=mul_ne_zero A.1 A.2.1
  have dB:levelOneSquareBD Y z≠0:=mul_ne_zero A.2.2.1 B
  have dC:levelOneSquareCD Y z≠0:=mul_ne_zero C D
  rw [A',B',C'] at R
  field_simp [dA,dB,dC] at R
  apply mul_left_cancel₀ A.2.2.1
  unfold levelOneSquareSecondaryPolynomial
  unfold levelOneSquareAN levelOneSquareBD at *
  linear_combination R

#print axioms level_one_actual_secondary_polynomial_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
