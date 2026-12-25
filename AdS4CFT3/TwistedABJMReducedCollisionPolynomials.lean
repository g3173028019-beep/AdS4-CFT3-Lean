import AdS4CFT3.TwistedABJMRankTwoReducedCollisionRows
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! # Explicit univariate cleared rank-two repeated-root tests
For each ζ satisfying τ²ζ^k=1, the one-variable collision
equations are rational in r and ζ/r. Multiply the actual
matter numerator and denominator at ζ/r by r². This
gives explicit degree-at-most k+4 polynomials for the lower
and upper reduced row equations and their genuine cleared
matter denominators. No extraneous denominator zero is
accepted as physical. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Polynomial Finset

def ratioNumPolynomial(Y:Flavors):ℂ[X]:=(1-C (Y 2)*X)*(1-C (Y 3)*X)
def ratioDenPolynomial(Y:Flavors):ℂ[X]:=(C (Y 0)-X)*(C (Y 1)-X)
def inverseNumPolynomial(Y:Flavors)(ζ:ℂ):ℂ[X]:=(X-C (Y 2*ζ))*(X-C (Y 3*ζ))
def inverseDenPolynomial(Y:Flavors)(ζ:ℂ):ℂ[X]:=(C (Y 0)*X-C ζ)*(C (Y 1)*X-C ζ)

def lowerCollisionRowDen(Y:Flavors)(ζ:ℂ):ℂ[X]:=inverseNumPolynomial Y ζ*ratioDenPolynomial Y
def upperCollisionRowDen(Y:Flavors)(ζ:ℂ):ℂ[X]:=ratioNumPolynomial Y*inverseDenPolynomial Y ζ

def lowerCollisionRowPolynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ:ℂ):ℂ[X]:=
  C τ*X^k*upperCollisionRowDen Y ζ-lowerCollisionRowDen Y ζ
def upperCollisionRowPolynomial(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ:ℂ):ℂ[X]:=
  C τ*X^k*lowerCollisionRowDen Y ζ-upperCollisionRowDen Y ζ

theorem ratioNumPolynomial_eval(Y:Flavors)(r:ℂ):
    (ratioNumPolynomial Y).eval r=numerator Y r:=by simp [ratioNumPolynomial,numerator]
theorem ratioDenPolynomial_eval(Y:Flavors)(r:ℂ):
    (ratioDenPolynomial Y).eval r=denominator Y r:=by simp [ratioDenPolynomial,denominator]
theorem inverseNumPolynomial_eval(Y:Flavors)(ζ r:ℂ)(nr:r≠0):
    (inverseNumPolynomial Y ζ).eval r=r^2*numerator Y (ζ/r):=by
  simp [inverseNumPolynomial,numerator]
  field_simp [nr] <;>ring
theorem inverseDenPolynomial_eval(Y:Flavors)(ζ r:ℂ)(nr:r≠0):
    (inverseDenPolynomial Y ζ).eval r=r^2*denominator Y (ζ/r):=by
  simp [inverseDenPolynomial,denominator]
  field_simp [nr] <;>ring

theorem lower_collision_den_eval_nonzero(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    (lowerCollisionRowDen Y ζ).eval r≠0:=by
  rw [lowerCollisionRowDen,eval_mul,inverseNumPolynomial_eval Y ζ r nr,ratioDenPolynomial_eval]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ nr) S.1) R.2

theorem upper_collision_den_eval_nonzero(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    (upperCollisionRowDen Y ζ).eval r≠0:=by
  rw [upperCollisionRowDen,eval_mul,inverseDenPolynomial_eval Y ζ r nr,ratioNumPolynomial_eval]
  exact mul_ne_zero R.1 (mul_ne_zero (pow_ne_zero _ nr) S.2)

theorem lower_collision_row_polynomial_eval(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    (lowerCollisionRowPolynomial k τ Y ζ).eval r=
      (collisionLowerRatioRow k τ Y ζ r-1)*(lowerCollisionRowDen Y ζ).eval r:=by
  unfold lowerCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen collisionLowerRatioRow matter
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,ratioNumPolynomial_eval,ratioDenPolynomial_eval,
    inverseNumPolynomial_eval Y ζ r nr,inverseDenPolynomial_eval Y ζ r nr]
  field_simp [nr,ny 0,ny 1,R.1,R.2,S.1,S.2] <;>ring

theorem upper_collision_row_polynomial_eval(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ r:ℂ)
    (nr:r≠0)(ny:∀a,Y a≠0)(R:regular Y r)(S:regular Y (ζ/r)):
    (upperCollisionRowPolynomial k τ Y ζ).eval r=
      (collisionUpperRatioRow k τ Y ζ r-1)*(upperCollisionRowDen Y ζ).eval r:=by
  unfold upperCollisionRowPolynomial lowerCollisionRowDen upperCollisionRowDen collisionUpperRatioRow matter
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,ratioNumPolynomial_eval,ratioDenPolynomial_eval,
    inverseNumPolynomial_eval Y ζ r nr,inverseDenPolynomial_eval Y ζ r nr]
  field_simp [nr,ny 0,ny 1,R.1,R.2,S.1,S.2] <;>ring

theorem ratioNumPolynomial_degree_le(Y:Flavors):(ratioNumPolynomial Y).natDegree≤2:=by
  unfold ratioNumPolynomial
  calc
    _≤(1-C (Y 2)*X).natDegree+(1-C (Y 3)*X).natDegree:=natDegree_mul_le
    _≤1+1:=Nat.add_le_add (by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_mul_le).trans (by simp))) (by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    _=2:=rfl

theorem degree_C_sub_X_le(a:ℂ):((C a-X):ℂ[X]).natDegree≤1:=
  (natDegree_sub_le _ _).trans (by simp)
theorem degree_X_sub_C_le(a:ℂ):((X-C a):ℂ[X]).natDegree≤1:=
  (natDegree_sub_le _ _).trans (by simp)
theorem degree_C_mul_X_sub_C_le(a b:ℂ):((C a*X-C b):ℂ[X]).natDegree≤1:=by
  have H:((C a*X):ℂ[X]).natDegree≤1:=natDegree_mul_le.trans (by simp)
  exact (natDegree_sub_le _ _).trans (max_le H (by simp))

theorem ratioDenPolynomial_degree_le(Y:Flavors):(ratioDenPolynomial Y).natDegree≤2:=by
  unfold ratioDenPolynomial
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_C_sub_X_le _) (degree_C_sub_X_le _))

theorem inverseNumPolynomial_degree_le(Y:Flavors)(ζ:ℂ):(inverseNumPolynomial Y ζ).natDegree≤2:=by
  unfold inverseNumPolynomial
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_X_sub_C_le _) (degree_X_sub_C_le _))

theorem inverseDenPolynomial_degree_le(Y:Flavors)(ζ:ℂ):(inverseDenPolynomial Y ζ).natDegree≤2:=by
  unfold inverseDenPolynomial
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_C_mul_X_sub_C_le _ _) (degree_C_mul_X_sub_C_le _ _))

theorem collisionDen_degree_le(Y:Flavors)(ζ:ℂ):
    (lowerCollisionRowDen Y ζ).natDegree≤4∧(upperCollisionRowDen Y ζ).natDegree≤4:=by
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add (inverseNumPolynomial_degree_le Y ζ) (ratioDenPolynomial_degree_le Y))
  · exact natDegree_mul_le.trans (Nat.add_le_add (ratioNumPolynomial_degree_le Y) (inverseDenPolynomial_degree_le Y ζ))

theorem collision_row_polynomial_degree_le(k:ℕ)(τ:ℂ)(Y:Flavors)(ζ:ℂ):
    (lowerCollisionRowPolynomial k τ Y ζ).natDegree≤k+4∧
      (upperCollisionRowPolynomial k τ Y ζ).natDegree≤k+4:=by
  obtain ⟨L,U⟩:=collisionDen_degree_le Y ζ
  have mulDegree(p:ℂ[X])(H:p.natDegree≤4):(C τ*X^k*p).natDegree≤k+4:=
    natDegree_mul_le.trans (Nat.add_le_add ((natDegree_mul_le).trans (by simp)) H)
  exact ⟨(natDegree_sub_le _ _).trans (max_le (mulDegree _ U) (L.trans (by omega))),
    (natDegree_sub_le _ _).trans (max_le (mulDegree _ L) (U.trans (by omega)))⟩

#print axioms lower_collision_row_polynomial_eval
#print axioms upper_collision_row_polynomial_eval
#print axioms collision_row_polynomial_degree_le
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
