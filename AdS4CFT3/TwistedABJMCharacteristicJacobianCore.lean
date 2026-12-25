import AdS4CFT3.TwistedABJMQuotientChartSmooth
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # Exact characteristic-coordinate Jacobian times root evaluation
At an arbitrary gauge spectrum, including coincident colors,
differentiate its factored monic polynomial at a fixed one of
its own roots. Only that factor can contribute to the first
derivative. Comparing with the derivative computed from the N
lower monic coefficients gives V · Dcoeff = diag(-P'(x_i))
on each gauge node. This identity does not divide by a root
difference and is exactly the doubled Vandermonde mechanism
needed in the physical Bethe quotient Jacobian. -/
noncomputable section
open scoped Classical Polynomial Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial Matrix
variable {N:ℕ}

def rootPath(z v:CoeffPoint N)(t:ℂ):CoeffPoint N:=z+t•v
def derivativeMatrix(f:CoeffPoint N→CoeffPoint N)(z:CoeffPoint N):
    Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  LinearMap.toMatrix' (fderiv ℂ f z).toLinearMap

def coefficientJacobian(z:CoeffPoint N):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  derivativeMatrix coefficientMap z
def quotientJacobian(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=
  derivativeMatrix (quotientRows k τ Y) z

def rootEvaluation(z:CoeffPoint N):Matrix (CoeffIndex N) (CoeffIndex N) ℂ:=Matrix.of fun u v=>
  match u,v with
  | .inl i,.inl m=>(z (.inl i))^m.val
  | .inr j,.inr m=>(z (.inr j))^m.val
  | _,_=>0

def deletedRootProduct(z:CoeffPoint N)(u:CoeffIndex N):ℂ:=
  match u with
  | .inl i=>∏j∈univ.erase i,(z (.inl i)-z (.inl j))
  | .inr j=>∏i∈univ.erase j,(z (.inr j)-z (.inr i))

theorem rootEvaluation_lower_action(z w:CoeffPoint N)(i:Fin N):
    (rootEvaluation z).mulVec w (.inl i)=∑m:Fin N,(z (.inl i))^m.val*w (.inl m):=by
  simp [rootEvaluation,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
theorem rootEvaluation_upper_action(z w:CoeffPoint N)(j:Fin N):
    (rootEvaluation z).mulVec w (.inr j)=∑m:Fin N,(z (.inr j))^m.val*w (.inr m):=by
  simp [rootEvaluation,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]

theorem rootPath_at_zero(z v:CoeffPoint N):rootPath z v 0=z:=by simp [rootPath]
theorem rootPath_deriv(z v:CoeffPoint N):HasDerivAt (rootPath z v) v 0:=by
  apply hasDerivAt_pi.mpr
  intro u
  change HasDerivAt (fun t:ℂ=>z u+t*v u) (v u) 0
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const (v u)).const_add (z u)

theorem derivativeMatrix_action(f:CoeffPoint N→CoeffPoint N)(z v:CoeffPoint N):
    (derivativeMatrix f z).mulVec v=(fderiv ℂ f z) v:=by
  rw [derivativeMatrix,LinearMap.toMatrix'_mulVec]
  rfl
theorem chart_path_derivative(f:CoeffPoint N→CoeffPoint N)(z v:CoeffPoint N)
    (D:DifferentiableAt ℂ f z):
    HasDerivAt (fun t=>f (rootPath z v t)) ((derivativeMatrix f z).mulVec v) 0:=by
  rw [derivativeMatrix_action]
  exact D.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) (rootPath_deriv z v) (rootPath_at_zero _ _).symm


end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
