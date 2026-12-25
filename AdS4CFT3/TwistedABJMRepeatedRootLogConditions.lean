import AdS4CFT3.TwistedABJMQuotientRepeatedDivisibility
import AdS4CFT3.TwistedABJMQuotientLocalContinuation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Exact physical first-jet conditions at any pure Weyl collision
At a matter-regular symmetric Bethe zero, each collided lower
eigenvalue satisfies k = Σ opposite-node logarithmic tangent
edges. Each collided upper eigenvalue satisfies k = −Σ
opposite-node tangent edges. This uses the actual rational row
derivative and the complete monic multiplicity, not an
unjustified distinct-root limit of the original Jacobian. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial Matrix
variable {N:ℕ}

theorem lower_cleared_scalar_derivative_on_log_axis {k:ℕ}{τ:ℂ}{Y:Flavors}
    (z:CoeffPoint N)(i:Fin N):
    HasDerivAt
      (fun t=>clearedRows k τ Y (rootPath z (logVelocity z (joinTuples (Pi.single i 1) (fun _=>0))) t) (.inl i))
      ((lowerRowPolynomial k Y (upperTuple z)).derivative.eval (lowerTuple z i)*lowerTuple z i) 0:=by
  let w:CoeffPoint N:=joinTuples (Pi.single i 1) (fun _=>0)
  let p:=lowerRowPolynomial k Y (upperTuple z)
  have U(t:ℂ):upperTuple (rootPath z (logVelocity z w) t)=upperTuple z:=by
    funext j
    simp [upperTuple,rootPath,logVelocity,w,joinTuples]
  have D:HasDerivAt (fun t=>rootPath z (logVelocity z w) t (.inl i)) (lowerTuple z i) 0:=by
    simpa [logVelocity,w,joinTuples,lowerTuple] using path_coordinate_deriv z (logVelocity z w) (.inl i)
  have C:= (p.hasDerivAt (lowerTuple z i)).comp_of_eq (0:ℂ) D (by rw [rootPath_at_zero];rfl)
  apply C.congr_of_eventuallyEq
  exact .of_forall (fun t=>by
    change (lowerRowPolynomial k Y (upperTuple (rootPath z (logVelocity z w) t))).eval _=p.eval _
    rw [U]
    rfl)

theorem upper_cleared_scalar_derivative_on_log_axis {k:ℕ}{τ:ℂ}{Y:Flavors}
    (z:CoeffPoint N)(j:Fin N):
    HasDerivAt
      (fun t=>clearedRows k τ Y (rootPath z (logVelocity z (joinTuples (fun _=>0) (Pi.single j 1))) t) (.inr j))
      ((upperRowPolynomial k τ Y (lowerTuple z)).derivative.eval (upperTuple z j)*upperTuple z j) 0:=by
  let w:CoeffPoint N:=joinTuples (fun _=>0) (Pi.single j 1)
  let p:=upperRowPolynomial k τ Y (lowerTuple z)
  have L(t:ℂ):lowerTuple (rootPath z (logVelocity z w) t)=lowerTuple z:=by
    funext i
    simp [lowerTuple,rootPath,logVelocity,w,joinTuples]
  have D:HasDerivAt (fun t=>rootPath z (logVelocity z w) t (.inr j)) (upperTuple z j) 0:=by
    simpa [logVelocity,w,joinTuples,upperTuple] using path_coordinate_deriv z (logVelocity z w) (.inr j)
  have C:=(p.hasDerivAt (upperTuple z j)).comp_of_eq (0:ℂ) D (by rw [rootPath_at_zero];rfl)
  apply C.congr_of_eventuallyEq
  exact .of_forall (fun t=>by
    change (upperRowPolynomial k τ Y (lowerTuple (rootPath z (logVelocity z w) t))).eval _=p.eval _
    rw [L]
    rfl)

theorem lower_repeated_root_true_log_condition {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j):
    (k:ℂ)=∑ℓ:Fin N,tangentEdge Y (upperTuple z ℓ/lowerTuple z i):=by
  have J:=(quotient_zero_repeated_root_derivatives ny B z Q).1 i j ne eq
  have D:=lower_cleared_scalar_derivative_on_log_axis (τ:=τ) (k:=k) (Y:=Y) z i
  rw [J,zero_mul] at D
  let w:CoeffPoint N:=joinTuples (Pi.single i 1) (fun _=>0)
  have S:=zero_quotient_recovers_original ny B z R Q
  have E:=actual_cleared_row_log_derivative ny z w R S (.inl i)
  have zero:((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inl i))=0:=
    (mul_eq_zero.mp (E.unique D)).resolve_left (genuine_denominator_rows_nonzero R (.inl i))
  rw [original_lower_log_action] at zero
  simp only [w,joinTuples,Sum.elim_inl,Sum.elim_inr,Pi.single_eq_same,zero_sub,mul_one,mul_neg,
    Finset.sum_neg_distrib] at zero
  exact sub_eq_zero.mp (by simpa [lowerTuple,upperTuple,sub_eq_add_neg] using zero)

theorem upper_repeated_root_true_log_condition {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:upperTuple z i=upperTuple z j):
    (k:ℂ)=-∑ℓ:Fin N,tangentEdge Y (upperTuple z i/lowerTuple z ℓ):=by
  have J:=(quotient_zero_repeated_root_derivatives ny B z Q).2 i j ne eq
  have D:=upper_cleared_scalar_derivative_on_log_axis (τ:=τ) (k:=k) (Y:=Y) z i
  rw [J,zero_mul] at D
  let w:CoeffPoint N:=joinTuples (fun _=>0) (Pi.single i 1)
  have S:=zero_quotient_recovers_original ny B z R Q
  have E:=actual_cleared_row_log_derivative ny z w R S (.inr i)
  have zero:((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inr i))=0:=
    (mul_eq_zero.mp (E.unique D)).resolve_left (genuine_denominator_rows_nonzero R (.inr i))
  rw [original_upper_log_action] at zero
  simp only [w,joinTuples,Sum.elim_inl,Sum.elim_inr,Pi.single_eq_same,sub_zero,mul_one] at zero
  exact eq_neg_of_add_eq_zero_left zero

#print axioms lower_repeated_root_true_log_condition
#print axioms upper_repeated_root_true_log_condition
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
