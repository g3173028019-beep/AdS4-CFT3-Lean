import AdS4CFT3.MellinOddKKMarkedCollinearPolynomial
import Mathlib.Algebra.Polynomial.Roots
/-!
# Exact finite basis for the bounded Taylor polynomial

The common hypergeometric envelope of a physical descendant leaves
polynomials in x=n−s of degree ≤D=J−s. The normalized collinear
spin s+k contributes the polynomial
   x^{underline k} (B+x+k)_{D−k}, B=2(A+s)>0.
These form a triangular degree-D basis, not just D+1 coincident
sample values: subtracting the unique coefficients leaves a
degree-D polynomial with D+1 distinct roots, hence zero globally.
-/
namespace AdS4CFT3.MellinOddKKCollinearRationalBasis
open Finset Polynomial
open MellinOddKKMarkedCollinearPolynomial (rising degree_rising evaluation)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def wave (B:ℚ) (D k:ℕ):ℚ[X]:=descPochhammer ℚ k*rising (B+k) (D-k)

theorem degree (B:ℚ) (D k:ℕ) (H:k≤D):(wave B D k).natDegree≤D:=by
  unfold wave
  apply (natDegree_mul_le ..).trans
  rw [descPochhammer_natDegree]
  have R:=degree_rising (B+k) (D-k)
  omega

theorem below (B:ℚ) (D k x:ℕ) (H:x<k):(wave B D k).eval (x:ℚ)=0:=by
  unfold wave;rw [eval_mul,descPochhammer_eval_natCast_of_lt H,zero_mul]

theorem diagonal {B:ℚ} (HB:0<B) (D k:ℕ):0<(wave B D k).eval (k:ℚ):=by
  unfold wave
  rw [eval_mul,descPochhammer_eval_eq_descFactorial,evaluation]
  have H:k.descFactorial k=k.factorial:=by
    have Q:=Nat.factorial_mul_descFactorial (by rfl:k≤k)
    simpa using Q
  rw [H]
  exact mul_pos (by positivity) (positive (by positivity) _)

def residual (B:ℚ) (D:ℕ) (p:ℚ[X]):ℕ→ℚ[X]
  | 0=>p
  | n+1=>residual B D p n-
    C ((residual B D p n).eval (n:ℚ)/(wave B D n).eval (n:ℚ))*wave B D n

def coefficient (B:ℚ) (D:ℕ) (p:ℚ[X]) (n:ℕ):ℚ:=
  (residual B D p n).eval (n:ℚ)/(wave B D n).eval (n:ℚ)

theorem roots {B:ℚ} (HB:0<B) (D:ℕ) (p:ℚ[X]) (n:ℕ):
    ∀x,x<n→(residual B D p n).eval (x:ℚ)=0:=by
  induction n with
  | zero=>intro x h;omega
  | succ n ih=>
    intro x h;unfold residual
    rw [eval_sub,eval_mul,eval_C]
    by_cases H:x=n
    · subst x;rw [div_mul_cancel₀ _ (diagonal HB D n).ne',sub_self]
    · rw [ih x (by omega),below B D n x (by omega),mul_zero,sub_zero]

theorem cap (B:ℚ) (D:ℕ) (p:ℚ[X]) (P:p.natDegree≤D) (n:ℕ) (H:n≤D+1):
    (residual B D p n).natDegree≤D:=by
  induction n with
  | zero=>exact P
  | succ n ih=>
    unfold residual
    apply (natDegree_sub_le ..).trans
    exact max_le (ih (by omega)) ((natDegree_C_mul_le ..).trans (degree B D n (by omega)))

theorem final_zero {B:ℚ} (HB:0<B) (D:ℕ) (p:ℚ[X]) (P:p.natDegree≤D):
    residual B D p (D+1)=0:=by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun x:Fin (D+1)=>(x.val:ℚ))
  · intro i j H;apply Fin.ext;change (i.val:ℚ)=(j.val:ℚ) at H;exact_mod_cast H
  · intro x;exact roots HB D p (D+1) x (x.isLt)
  · rw [Fintype.card_fin];exact Nat.lt_succ_of_le (cap B D p P _ (by omega))

theorem residual_eq (B:ℚ) (D:ℕ) (p:ℚ[X]) (n:ℕ):
    residual B D p n=p-∑k∈range n,C (coefficient B D p k)*wave B D k:=by
  induction n with
  | zero=>simp [residual]
  | succ n ih=>
    rw [residual,sum_range_succ,←sub_sub,←ih]
    rfl

theorem spans {B:ℚ} (HB:0<B) (D:ℕ) (p:ℚ[X]) (P:p.natDegree≤D):
    p=∑k∈range (D+1),C (coefficient B D p k)*wave B D k:=by
  have Z:=final_zero HB D p P
  rw [residual_eq] at Z;exact sub_eq_zero.mp Z

#print axioms spans
end
end AdS4CFT3.MellinOddKKCollinearRationalBasis
