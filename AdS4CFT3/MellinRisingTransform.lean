import AdS4CFT3.MellinProjection
import Mathlib.Algebra.Polynomial.Derivative
/-! Rising-factorial Borel transform for the two physical crossed Taylor towers.
A vector with entry aₖ at k maps to aₖ k! Xᵏ. This turns their nontrivial
contour polynomials into the two powers (X−1)ⁿ and (−X)ⁿ. -/
namespace AdS4CFT3.MellinRisingTransform
open Polynomial Finset MellinProjection MellinQuadrature
noncomputable section
def φ (k:ℕ):List ℚ→ℚ[X]
  | []=>0
  | a::p=>C (a*k.factorial)*X^k+φ (k+1) p
theorem φ_add (k:ℕ)(p q:List ℚ):φ k (add p q)=φ k p+φ k q:=by
  induction p generalizing k q with
  | nil=>simp [φ,add]
  | cons a p ih=>cases q with
    | nil=>simp [φ,add]
    | cons b q=>simp only [add,φ,ih,add_mul,map_add];ring
theorem φ_scale (a:ℚ)(k:ℕ)(p:List ℚ):φ k (scale a p)=C a*φ k p:=by
  induction p generalizing k with
  | nil=>simp [φ,scale]
  | cons b p ih=>change C ((a*b)*(k.factorial:ℚ))*X^k+φ (k+1) (scale a p)=_
                 rw [ih,φ];simp only [map_mul];ring
def Z (p:ℚ[X]):ℚ[X]:=X*p+(X^2-X)*derivative p
theorem Z_add (p q:ℚ[X]):Z (p+q)=Z p+Z q:=by simp only [Z,map_add];ring
theorem Z_C_mul (a:ℚ)(p:ℚ[X]):Z (C a*p)=C a*Z p:=by simp [Z];ring
theorem Z_prod (p q:ℚ[X]):Z (p*q)=Z p*q+(X^2-X)*p*q.derivative:=by
  simp only [Z,derivative_mul];ring
theorem Z_mono (k:ℕ):Z (X^k)=(((k:ℚ[X])+1)*X-(k:ℚ[X]))*X^k:=by
  induction k with
  | zero=>simp [Z]
  | succ k ih=>rw [pow_succ,Z_prod,ih,derivative_X];push_cast;ring
theorem φ_z (k:ℕ)(p:List ℚ):φ k (mulZ k p)=Z (φ k p):=by
  induction p generalizing k with
  | nil=>simp [φ,mulZ,Z]
  | cons a p ih=>
    simp only [mulZ,φ,φ_add,ih,Z_add,Z_C_mul,Z_mono,Nat.factorial_succ,add_zero,pow_succ]
    push_cast;simp only [map_neg,map_mul,map_natCast,map_add,map_one];ring
theorem Z_left (n:ℕ):Z ((X-1)^n)=((n:ℚ[X])+1)*X*(X-1)^n:=by
  induction n with
  | zero=>simp [Z]
  | succ n ih=>rw [pow_succ,Z_prod,ih];simp only [map_sub,derivative_X,derivative_one,sub_zero];push_cast;ring
theorem Z_right (n:ℕ):Z ((-X)^n)=(((n:ℚ[X])+1)*X-(n:ℚ[X]))*(-X)^n:=by
  induction n with
  | zero=>simp [Z]
  | succ n ih=>rw [pow_succ,Z_prod,ih];simp only [map_neg,derivative_X];push_cast;ring
theorem towers (n:ℕ):φ 0 (MellinProjection.lp n)=(X-1)^n ∧ φ 0 (rp n)=(-X)^n:=by
  induction n with
  | zero=>simp [MellinProjection.lp,rp,MellinQuadrature.taylor,φ]
  | succ n ih=>
    have hc:C (1/((n:ℚ)+1)) * ((n:ℚ[X])+1)=1:=by
      rw [←show C ((n:ℚ)+1)=(n:ℚ[X])+1 by simp,←map_mul];field_simp <;>simp
    simp only [MellinProjection.lp,rp] at *
    constructor
    · rw [MellinQuadrature.taylor,φ_scale,φ_add,φ_scale,φ_scale,φ_z,ih.1,Z_left,pow_succ]
      simp only [map_one,map_neg,map_sub,map_natCast,map_zero];linear_combination ((X-1)^n*(X-1))*hc
    · rw [MellinQuadrature.taylor,φ_scale,φ_add,φ_scale,φ_scale,φ_z,ih.2,Z_right,pow_succ]
      simp only [map_one,map_neg,map_sub,map_natCast,map_zero];linear_combination ((-X)^n*(-X))*hc
#print axioms towers
end
end AdS4CFT3.MellinRisingTransform
