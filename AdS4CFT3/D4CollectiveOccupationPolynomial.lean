import AdS4CFT3.D4CollectiveCharacter
import Mathlib.Algebra.Polynomial.Derivative

/-! # Exact order-three vanishing of the refined collective character

Equality of bosonic and fermionic dimensions only fixes the value at
the parity fugacity y=−1. The seven genuine section ranks determine
the entire occupation-graded polynomial. Globally it need not factor
as six independent copies of a single two-state system: at N≥3 the
zero at y=−1 has *exactly* order three and its normalized leading
coefficient is eight, independent of flux. This statement concerns
occupation grading, not the existence of three global supercharges
or an unregulated one-loop determinant. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveOccupationPolynomial
open D4CollectiveCharacter (occupations)

def b (N : ℕ) := 8*N-12
def c (N : ℕ) := 2*(N-1)*(N-3)
def d (N : ℕ) := (N-1).choose 3

/-- Expanded coefficients of the shifted-binomial form. All entries
are natural numbers, including the endpoint N=3 with no top mode. -/
def expanded (N : ℕ) : Fin 7 → ℕ := ![
  8+b N+c N+d N,24+4*b N+5*c N+6*d N,
  24+6*b N+10*c N+15*d N,8+4*b N+10*c N+20*d N,
  b N+5*c N+15*d N,c N+6*d N,d N]

theorem interior (k : ℕ) : occupations (k+4)=expanded (k+4) := by
  have o0 := D4CollectiveCharacter.shell_zero (k+4)
  have o1 := D4CollectiveCharacter.shell_one (k+4)
  have o2 := D4CollectiveCharacter.shell_two (k+4)
  have o3 := D4CollectiveCharacter.shell_three (k+4)
  have o4 := D4CollectiveCharacter.shell_four (k+4)
  have o5 := D4CollectiveCharacter.shell_five (k+4)
  have o6 := D4CollectiveCharacter.shell_six (k+4)
  have c0 := D4BosonicCharacter.choose3 (k+4)
  have c1 := D4BosonicCharacter.choose3 (k+2)
  have c2 := D4BosonicCharacter.choose3 k
  rw [show k+4-1=k+3 by omega] at o2 o3 o6
  rw [show k+4-2=k+2 by omega,show k+2-1=k+1 by omega] at o4
  rw [show k+4-3=k+1 by omega] at o5
  have aa : b (k+4)=8*k+20 := by unfold b; omega
  have bb : c (k+4)=2*(k+3)*(k+1) := by
    rw [c,show k+4-1=k+3 by omega,show k+4-3=k+1 by omega]
  have cc : d (k+4)=(k+3).choose 3 := by rw [d,show k+4-1=k+3 by omega]
  have form : 3*(k+3)^2+6*(k+3)-8=3*k^2+24*k+37 := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith : 8≤3*(k+3)^2+6*(k+3))]
    ring
  rw [form] at o3
  ring_nf at o0 o1 o2 o3 o4 o5 o6 c0 c1 c2
  unfold expanded; rw [aa,bb,cc]
  funext i; fin_cases i
  · change occupations (k+4) 0=8+(8*k+20)+(2*(k+3)*(k+1))+((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 1=24+4*(8*k+20)+5*(2*(k+3)*(k+1))+6*((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 2=24+6*(8*k+20)+10*(2*(k+3)*(k+1))+15*((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 3=8+4*(8*k+20)+10*(2*(k+3)*(k+1))+20*((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 4=(8*k+20)+5*(2*(k+3)*(k+1))+15*((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 5=(2*(k+3)*(k+1))+6*((k+3).choose 3)
    ring_nf; omega
  · change occupations (k+4) 6=((k+3).choose 3)
    ring_nf; omega

theorem coeffs {N : ℕ} (h : 3≤N) : occupations N=expanded N := by
  by_cases q : N=3
  · subst N; rw [D4CollectiveCharacter.small_flux.2.2.2.1]; decide
  · simpa only [show N-4+4=N by omega] using interior (N-4)

/-- Full generating polynomial over arbitrary commutative coefficient
rings, so y=−1 and a formal indeterminate are equally legitimate. -/
def value {R : Type*} [CommRing R] (a : Fin 7 → ℕ) (y : R) : R :=
  (a 0:R)+(a 1:R)*y+(a 2:R)*y^2+(a 3:R)*y^3+
    (a 4:R)*y^4+(a 5:R)*y^5+(a 6:R)*y^6

def residual {R : Type*} [CommRing R] (N : ℕ) (y : R) :=
  8+(b N:R)*(1+y)+(c N:R)*(1+y)^2+(d N:R)*(1+y)^3

theorem factor {R : Type*} [CommRing R] {N : ℕ} (h : 3≤N) (y : R) :
    value (occupations N) y=(1+y)^3*residual N y := by
  rw [coeffs h]
  change ((8+b N+c N+d N:ℕ):R)+
    ((24+4*b N+5*c N+6*d N:ℕ):R)*y+
    ((24+6*b N+10*c N+15*d N:ℕ):R)*y^2+
    ((8+4*b N+10*c N+20*d N:ℕ):R)*y^3+
    ((b N+5*c N+15*d N:ℕ):R)*y^4+
    ((c N+6*d N:ℕ):R)*y^5+
    ((d N:ℕ):R)*y^6 = _
  push_cast; unfold residual; ring

theorem at_parity {R : Type*} [CommRing R] (N : ℕ) : residual N (-1:R) = 8 := by
  simp [residual]

open Polynomial
def poly (N : ℕ) : ℚ[X] := value (occupations N) X
def bottom : ℚ[X] := 1+X

theorem three_factors {N : ℕ} (h : 3≤N) : bottom^3 ∣ poly N :=
  ⟨residual N X,factor h _⟩

theorem eval_residual (N : ℕ) : (residual N (X:ℚ[X])).eval (-1) = 8 := by
  simp [residual]

theorem bottom_nonzero : bottom≠0 := by
  intro h
  have a := congrArg (Polynomial.eval (0:ℚ)) h
  norm_num [bottom] at a

theorem not_four_factors {N : ℕ} (h : 3≤N) : ¬ bottom^4 ∣ poly N := by
  rintro ⟨q,hq⟩
  have eq : bottom^3*residual N (X:ℚ[X]) = bottom^3*(bottom*q) := calc
    _ = poly N := (factor h _).symm
    _ = bottom^4*q := hq
    _ = _ := by ring
  have e := mul_left_cancel₀ (pow_ne_zero 3 bottom_nonzero) eq
  have contradiction := congrArg (Polynomial.eval (-1:ℚ)) e
  rw [eval_residual] at contradiction
  norm_num [bottom] at contradiction

/-- The third normalized occupation supermoment is the first nonzero
one. This is the coefficient of u³ in P_N(−1+u), not its third raw
moment; the latter carries an additional factor of 3!. -/
theorem around_parity {R : Type*} [CommRing R] {N : ℕ} (h : 3≤N) (u : R) :
    value (occupations N) (-1+u)=8*u^3+(b N:R)*u^4+(c N:R)*u^5+(d N:R)*u^6 := by
  rw [factor h]; unfold residual; ring

theorem low_values :
    poly 0=1 ∧ poly 1=4+8*X ∧ poly 2=10+30*X+28*X^2+4*X^3 := by
  rcases D4CollectiveCharacter.small_flux with ⟨a,b,c,_⟩
  simp [poly,a,b,c,value]

end AdS4CFT3.D4CollectiveOccupationPolynomial
#print axioms AdS4CFT3.D4CollectiveOccupationPolynomial.factor
#print axioms AdS4CFT3.D4CollectiveOccupationPolynomial.not_four_factors
