import AdS4CFT3.TwistedABJMQuotientPolynomialPerturbation
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! # The actual symmetric quotient determinant is a literal polynomial

At all coefficient points, the analytic Jacobian used in
the extended handle equals evaluation of the algebraic
matrix of formal partial derivatives of the genuine
monic-remainder row polynomials. This includes the
Weyl-discriminant locus. The resulting determinant
polynomial permits exact algebraic saturation by the
nonzero handle/Jacobian condition, without inserting the
physical Vandermonde as an extra or forbidden divisor.

The partial derivative/evaluation identification is
checked by induction on the multivariate polynomial and
one basis coordinate path; no analytic derivative
assumption is added. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial Matrix

theorem mvPolynomial_basis_path_hasDerivAt {N:ℕ}
    (p:MvPolynomial (CoeffIndex N) ℂ)(c:CoeffPoint N)(j:CoeffIndex N):
    HasDerivAt (fun t:ℂ=>MvPolynomial.eval (rootPath c (Pi.single j 1) t) p)
      (MvPolynomial.eval c (MvPolynomial.pderiv j p)) 0:=by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C,MvPolynomial.pderiv_C,map_zero] using
      (hasDerivAt_const (0:ℂ) a)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have D:HasDerivAt (fun t:ℂ=>rootPath c (Pi.single j 1) t i)
        ((Pi.single (M:=fun _ : CoeffIndex N=>ℂ) j 1) i) 0:=by
      simpa using (hasDerivAt_pi.mp (rootPath_deriv c (Pi.single j 1))) i
    have H:=hp.mul D
    simp only [MvPolynomial.eval_X,map_mul,MvPolynomial.pderiv_mul,map_add,
      MvPolynomial.pderiv_X,rootPath_at_zero] at H ⊢
    have E:MvPolynomial.eval c
        (Pi.single (M:=fun _ : CoeffIndex N=>MvPolynomial (CoeffIndex N) ℂ) j 1 i)=
        Pi.single (M:=fun _ : CoeffIndex N=>ℂ) j 1 i:=by
      by_cases Eq:i=j
      · subst i;simp
      · simp [Pi.single_eq_of_ne Eq]
    rw [E]
    exact H

def quotientFormalJacobianPolynomial {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors):
    Matrix (CoeffIndex N) (CoeffIndex N) (MvPolynomial (CoeffIndex N) ℂ):=
  Matrix.of fun i j=>MvPolynomial.pderiv j (quotientRowPolynomial k τ Y i)

theorem quotient_formal_jacobian_eval {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N):
    (quotientFormalJacobianPolynomial (N:=N) k τ Y).map (MvPolynomial.eval c)=quotientJacobian k τ Y c:=by
  ext i j
  change MvPolynomial.eval c (MvPolynomial.pderiv j (quotientRowPolynomial k τ Y i))=quotientJacobian k τ Y c i j
  have P:=mvPolynomial_basis_path_hasDerivAt (quotientRowPolynomial k τ Y i) c j
  simp only [quotientRowPolynomial_eval] at P
  have H:=chart_path_derivative (quotientRows k τ Y) c (Pi.single j 1)
    ((quotient_rows_contDiff k τ Y).differentiable (by norm_num) c)
  have E:((derivativeMatrix (quotientRows k τ Y) c).mulVec (Pi.single j 1)) i=
      quotientJacobian k τ Y c i j:=by
    rw [Matrix.mulVec_single]
    simp only [MulOpposite.op_one,one_smul]
    rfl
  exact (P.unique ((hasDerivAt_pi.mp H) i)).trans E

def quotientDeterminantPolynomial(N k:ℕ)(τ:ℂ)(Y:Flavors):MvPolynomial (CoeffIndex N) ℂ:=
  (quotientFormalJacobianPolynomial k τ Y).det

theorem quotient_determinant_polynomial_eval {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N):
    MvPolynomial.eval c (quotientDeterminantPolynomial N k τ Y)=(quotientJacobian k τ Y c).det:=by
  unfold quotientDeterminantPolynomial
  rw [RingHom.map_det]
  change ((quotientFormalJacobianPolynomial (N:=N) k τ Y).map (MvPolynomial.eval c)).det=_
  rw [quotient_formal_jacobian_eval]

#print axioms quotient_formal_jacobian_eval
#print axioms quotient_determinant_polynomial_eval
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
