import AdS4CFT3.TwistedABJMFiniteLimitMultiplicity
/-! # True repeated-root slopes through chiral matter singularities
At a lower repeated root ξ_i with a flavor-2 numerator edge and
a flavor-1 denominator edge, the two cleared original
polynomial products both contain X-ξ_i, with the denominator
pole contributing an additional Y₁. Differentiating their
difference at the repeated root retains the other three
letters and every exterior edge. This is the actual first
nontrivial singular row identity required by a repeated-root
collision, including the rank-three five-active degeneration.
It does not divide by zero-defect scattering at the boundary. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem derivative_eval_common_linear {P Q:ℂ[X]}{z:ℂ}
    (H:((X-C z)*P-(X-C z)*Q).derivative.eval z=0):
    P.eval z=Q.eval z:=by
  simp only [derivative_sub,derivative_mul,derivative_X,derivative_C,sub_zero,eval_sub,eval_add,
    eval_mul,eval_one,one_mul,eval_X,eval_C,sub_self,zero_mul,add_zero,sub_eq_zero] at H
  exact H

theorem repeated_chiral_lower_row_actual_slope
    {Y:Flavors}{k:ℕ}{η:J→ℂ}{z:ℂ}{u v:J}
    (A:z=Y 2*η u)(D:Y 1*z=η v)
    (H:(lowerRowPolynomial k Y η).derivative.eval z=0):
    z^k*(Y 0*Y 1)^(Fintype.card J)*(z-Y 3*η u)*
      (∏j∈univ.erase u,edgeNum Y z (η j))=
      Y 1*(Y 0*z-η v)*(∏j∈univ.erase v,edgeDen Y z (η j)):=by
  let P:ℂ[X]:=X^k*C ((Y 0*Y 1)^(Fintype.card J))*(X-C (Y 3*η u))*
    (∏j∈univ.erase u,(X-C (Y 2*η j))*(X-C (Y 3*η j)))
  let Q:ℂ[X]:=C (Y 1)*(C (Y 0)*X-C (η v))*
    (∏j∈univ.erase v,(C (Y 0)*X-C (η j))*(C (Y 1)*X-C (η j)))
  have E:lowerRowPolynomial k Y η=(X-C z)*P-(X-C z)*Q:=by
    unfold lowerRowPolynomial P Q
    rw [←mul_prod_erase _ _ (mem_univ u),←mul_prod_erase _ _ (mem_univ v)]
    have F:C (Y 1)*X-C (η v)=C (Y 1)*(X-C z):=by rw [←D,map_mul];ring
    rw [←A,F]
    ring
  rw [E] at H
  have R:=derivative_eval_common_linear H
  simpa [P,Q,edgeNum,edgeDen,eval_prod] using R

theorem repeated_chiral_upper_row_actual_slope
    {Y:Flavors}{k:ℕ}{τ:ℂ}{ξ:J→ℂ}{z:ℂ}{i h:J}
    (A:ξ i=Y 2*z)(D:Y 1*ξ h=z)
    (H:(upperRowPolynomial k τ Y ξ).derivative.eval z=0):
    τ*(z^k*(Y 0*Y 1)^(Fintype.card J))*Y 2*(ξ i-Y 3*z)*
      (∏j∈univ.erase i,edgeNum Y (ξ j) z)=
      (Y 0*ξ h-z)*(∏j∈univ.erase h,edgeDen Y (ξ j) z):=by
  let P:ℂ[X]:=C τ*(X^k*C ((Y 0*Y 1)^(Fintype.card J)))*(-C (Y 2))*
    (C (ξ i)-C (Y 3)*X)*(∏j∈univ.erase i,(C (ξ j)-C (Y 2)*X)*(C (ξ j)-C (Y 3)*X))
  let Q:ℂ[X]:=-(C (Y 0*ξ h)-X)*
    (∏j∈univ.erase h,(C (Y 0*ξ j)-X)*(C (Y 1*ξ j)-X))
  have E:upperRowPolynomial k τ Y ξ=(X-C z)*P-(X-C z)*Q:=by
    unfold upperRowPolynomial P Q
    rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _ (mem_univ h)]
    have F:C (ξ i)-C (Y 2)*X=(-C (Y 2))*(X-C z):=by rw [A,map_mul];ring
    have G:C (Y 1*ξ h)-X=-(X-C z):=by rw [D];ring
    rw [F,G]
    ring
  rw [E] at H
  have R:=derivative_eval_common_linear H
  simp only [P,Q,eval_mul,eval_C,eval_X,eval_pow,eval_neg,eval_sub,eval_prod,edgeNum,edgeDen] at R
  unfold edgeNum edgeDen
  linear_combination -R

#print axioms repeated_chiral_lower_row_actual_slope
#print axioms repeated_chiral_upper_row_actual_slope
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
