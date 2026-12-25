import AdS4CFT3.TwistedABJMFiniteChiralRepeatedRowSlope
/-! # The complementary upper derivative with a flavor-0 pole
The first numerator edge of the oriented chiral square shares
its upper vertex with a flavor-0 pole. Its actual derivative
identity at a repeated upper root differs from the previous
flavor-1 case only by the unsingular denominator letter.
This retains the exact sign and Chern-Simons power in the
original upper polynomial. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem repeated_chiral_upper_row_actual_slope_pole_zero
    {Y:Flavors}{k:ℕ}{τ:ℂ}{ξ:J→ℂ}{z:ℂ}{i h:J}
    (A:ξ i=Y 2*z)(D:Y 0*ξ h=z)
    (H:(upperRowPolynomial k τ Y ξ).derivative.eval z=0):
    τ*(z^k*(Y 0*Y 1)^(Fintype.card J))*Y 2*(ξ i-Y 3*z)*
      (∏j∈univ.erase i,edgeNum Y (ξ j) z)=
      (Y 1*ξ h-z)*(∏j∈univ.erase h,edgeDen Y (ξ j) z):=by
  let P:ℂ[X]:=C τ*(X^k*C ((Y 0*Y 1)^(Fintype.card J)))*(-C (Y 2))*
    (C (ξ i)-C (Y 3)*X)*(∏j∈univ.erase i,(C (ξ j)-C (Y 2)*X)*(C (ξ j)-C (Y 3)*X))
  let Q:ℂ[X]:=-(C (Y 1*ξ h)-X)*
    (∏j∈univ.erase h,(C (Y 0*ξ j)-X)*(C (Y 1*ξ j)-X))
  have E:upperRowPolynomial k τ Y ξ=(X-C z)*P-(X-C z)*Q:=by
    unfold upperRowPolynomial P Q
    rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _ (mem_univ h)]
    have F:C (ξ i)-C (Y 2)*X=(-C (Y 2))*(X-C z):=by rw [A,map_mul];ring
    have G:C (Y 0*ξ h)-X=-(X-C z):=by rw [D];ring
    rw [F,G]
    ring
  rw [E] at H
  have R:=derivative_eval_common_linear H
  simp only [P,Q,eval_mul,eval_C,eval_X,eval_pow,eval_neg,eval_sub,eval_prod,edgeNum,edgeDen] at R
  unfold edgeNum edgeDen
  linear_combination -R

#print axioms repeated_chiral_upper_row_actual_slope_pole_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
