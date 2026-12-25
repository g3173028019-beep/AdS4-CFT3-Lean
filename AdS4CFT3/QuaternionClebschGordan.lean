import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
/-! # Constructive SU(2) matrix-coefficient straightening
In any complex commutative algebra with ad−bc=1, the coefficients of
(a+tc)^r(b+td)^s are stable under multiplication by each matrix entry.
The recursion is derived with the polynomial derivative, not Peter–Weyl.
-/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open Polynomial
variable {A : Type*} [CommRing A]
def p (a b c d : A) (r s : ℕ) : A[X] :=
  (C a+X*C c)^r*(C b+X*C d)^s
theorem step_a (a b c d : A) (r s : ℕ) :
    p a b c d (r+1) s=C a*p a b c d r s+X*(C c*p a b c d r s) := by
  simp only [p,pow_succ];ring
theorem step_b (a b c d : A) (r s : ℕ) :
    p a b c d r (s+1)=C b*p a b c d r s+X*(C d*p a b c d r s) := by
  simp only [p,pow_succ];ring
theorem cg_c (a b c d : A) (h : a*d-b*c=1) (r s : ℕ) :
    (p a b c d (r+1) s).derivative=
      C ((r: A)+s+1)*C c*p a b c d r s+C (s:A)*p a b c d r (s-1) := by
  have hu : C a*C d-C b*C c=(1:A[X]) := by rw [←map_mul,←map_mul,←map_sub,h,map_one]
  cases s with
  | zero =>
    simp [p,derivative_pow_succ];ring
  | succ s =>
    simp only [p,derivative_mul,derivative_pow_succ,derivative_add,derivative_C,derivative_X,
      zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,Nat.succ_sub_one,Nat.cast_add_one,
      map_add,map_one,map_natCast]
    simp only [pow_succ]
    linear_combination (s+1:A[X])*(C a+X*C c)^r*(C b+X*C d)^s*hu
theorem cg_d (a b c d : A) (h : a*d-b*c=1) (r s : ℕ) :
    (p a b c d r (s+1)).derivative=
      C ((r:A)+s+1)*C d*p a b c d r s-C (r:A)*p a b c d (r-1) s := by
  have hu : C a*C d-C b*C c=(1:A[X]) := by rw [←map_mul,←map_mul,←map_sub,h,map_one]
  cases r with
  | zero =>
    simp [p,derivative_pow_succ];ring
  | succ r =>
    simp only [p,derivative_mul,derivative_pow_succ,derivative_add,derivative_C,derivative_X,
      zero_add,add_zero,zero_mul,mul_zero,one_mul,mul_one,Nat.succ_sub_one,Nat.cast_add_one,
      map_add,map_one,map_natCast]
    simp only [pow_succ]
    linear_combination -(r+1:A[X])*(C a+X*C c)^r*(C b+X*C d)^s*hu

variable [Algebra ℂ A]
def rawModes (a b c d : A) : Set A := {f | ∃ r s m:ℕ,f=(p a b c d r s).coeff m}
def spanModes (a b c d : A) : Submodule ℂ A := Submodule.span ℂ (rawModes a b c d)
theorem coeff_mem (a b c d : A) (r s m : ℕ) :
    (p a b c d r s).coeff m∈spanModes a b c d := Submodule.subset_span ⟨r,s,m,rfl⟩
theorem one_mem (a b c d:A) : (1:A)∈spanModes a b c d := by simpa [p] using coeff_mem a b c d 0 0 0
private theorem nat_scalar {S:Submodule ℂ A} (n:ℕ) {v:A} (hv:v∈S) : (n:A)*v∈S := by
  simpa [Algebra.smul_def] using S.smul_mem (n:ℂ) hv
private theorem cancel_nat {S:Submodule ℂ A} {n:ℕ} (hn:0<n) {v:A} (hv:(n:A)*v∈S) : v∈S := by
  have hz : (n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have h : (n:ℂ) • v∈S:=by simpa [Algebra.smul_def] using hv
  simpa [smul_smul,hz] using S.smul_mem ((n:ℂ)⁻¹) h
theorem mul_c_coeff (a b c d:A) (h:a*d-b*c=1) (r s m : ℕ) :
    c*(p a b c d r s).coeff m∈spanModes a b c d := by
  have H:=congrArg (fun z:A[X]=>z.coeff m) (cg_c a b c d h r s)
  simp only [coeff_derivative,coeff_add,mul_assoc,coeff_C_mul] at H
  apply cancel_nat (S:=spanModes a b c d) (n:=r+s+1) (by omega)
  push_cast
  rw [show ((r:A)+s+1)*(c*(p a b c d r s).coeff m)=
      (p a b c d (r+1) s).coeff (m+1)*(m+1)-(s:A)*(p a b c d r (s-1)).coeff m by linear_combination -H]
  apply (spanModes a b c d).sub_mem _ (nat_scalar s (coeff_mem a b c d r (s-1) m))
  simpa [mul_comm] using nat_scalar (m+1) (coeff_mem a b c d (r+1) s (m+1))
theorem mul_d_coeff (a b c d:A) (h:a*d-b*c=1) (r s m : ℕ) :
    d*(p a b c d r s).coeff m∈spanModes a b c d := by
  have H:=congrArg (fun z:A[X]=>z.coeff m) (cg_d a b c d h r s)
  simp only [coeff_derivative,coeff_sub,mul_assoc,coeff_C_mul] at H
  apply cancel_nat (S:=spanModes a b c d) (n:=r+s+1) (by omega)
  push_cast
  rw [show ((r:A)+s+1)*(d*(p a b c d r s).coeff m)=
      (p a b c d r (s+1)).coeff (m+1)*(m+1)+(r:A)*(p a b c d (r-1) s).coeff m by linear_combination -H]
  apply (spanModes a b c d).add_mem _ (nat_scalar r (coeff_mem a b c d (r-1) s m))
  simpa [mul_comm] using nat_scalar (m+1) (coeff_mem a b c d r (s+1) (m+1))
theorem mul_a_coeff (a b c d:A) (h:a*d-b*c=1) (r s m : ℕ) :
    a*(p a b c d r s).coeff m∈spanModes a b c d := by
  have H:=congrArg (fun z:A[X]=>z.coeff m) (step_a a b c d r s)
  cases m with
  | zero => simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero] at H
            exact H ▸ coeff_mem a b c d (r+1) s 0
  | succ m =>
    simp only [coeff_add,coeff_X_mul,coeff_C_mul] at H
    rw [show a*(p a b c d r s).coeff (m+1)=(p a b c d (r+1) s).coeff (m+1)-c*(p a b c d r s).coeff m by linear_combination -H]
    exact (spanModes a b c d).sub_mem (coeff_mem a b c d (r+1) s (m+1)) (mul_c_coeff _ _ _ _ h r s m)
theorem mul_b_coeff (a b c d:A) (h:a*d-b*c=1) (r s m : ℕ) :
    b*(p a b c d r s).coeff m∈spanModes a b c d := by
  have H:=congrArg (fun z:A[X]=>z.coeff m) (step_b a b c d r s)
  cases m with
  | zero => simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero] at H
            exact H ▸ coeff_mem a b c d r (s+1) 0
  | succ m =>
    simp only [coeff_add,coeff_X_mul,coeff_C_mul] at H
    rw [show b*(p a b c d r s).coeff (m+1)=(p a b c d r (s+1)).coeff (m+1)-d*(p a b c d r s).coeff m by linear_combination -H]
    exact (spanModes a b c d).sub_mem (coeff_mem a b c d r (s+1) (m+1)) (mul_d_coeff _ _ _ _ h r s m)
#print axioms mul_a_coeff
#print axioms mul_d_coeff
end AdS4CFT3.OneLoop.MatrixModes
