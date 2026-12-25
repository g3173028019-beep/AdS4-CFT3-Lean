import AdS4CFT3.MellinEvenKKPole
import Mathlib.Algebra.Group.ForwardDiff
/-! # All-charge continuous Hahn projection: finite-difference orthogonality

Here p=2b+2, m is the exchanged conformal spin, n the rising-polynomial
degree, and r the Mellin Taylor index. The Barnes moments are the physical
four-Gamma moments. When n<m, the full anti-hypergeometric projection
is exactly the m-th forward difference of a polynomial of degree m−1;
no special-function summation or spin-truncation assumption is used. -/
namespace AdS4CFT3.MellinEvenKKOrthogonal
open Finset Polynomial MellinProjection
noncomputable section
def F (n:ℕ):ℚ:=(n.factorial:ℚ)
theorem nz (n:ℕ):F n≠0:=by unfold F;exact_mod_cast n.factorial_ne_zero
theorem chooseQ {r m:ℕ}(h:r≤m):(m.choose r:ℚ)=F m/(F r*F (m-r)):=Nat.cast_choose ℚ h
def moment (b n r:ℕ):ℚ:=F (b+n+r)*F (b+n)*F (b+r)*F b/F (2*b+n+r+1)
def projected (b m n:ℕ):ℚ:=∑r∈range (m+1),anti (b+m) (m-r)*(-1)^r/F r*moment b n r
def RP (b:ℕ):ℕ→ℚ[X]
 | 0=>1
 | n+1=>(X+C ((b:ℚ)+1+n))*RP b n
theorem degree (b n:ℕ):(RP b n).natDegree≤n:=by
  induction n with
  | zero=>simp [RP]
  | succ n ih=>
    rw [RP];have a:(X+C ((b:ℚ)+1+n)).natDegree≤1:=by compute_degree
    exact (natDegree_mul_le).trans (by omega)
theorem eval_RP (b n r:ℕ):(RP b n).eval (r:ℚ)=F (b+r+n)/F (b+r):=by
  induction n with
  | zero=>simp [RP,nz]
  | succ n ih=>
    rw [RP,eval_mul,eval_add,eval_X,eval_C,ih,show b+r+(n+1)=(b+r+n)+1 by omega]
    have s (k:ℕ):F (k+1)=((k:ℚ)+1)*F k:=by unfold F;rw [Nat.factorial_succ];push_cast;ring
    rw [s];push_cast;ring
def test (b m n:ℕ):=RP b n*RP (2*b+n+1) (m-n-1)
def factor (b m n:ℕ):ℚ:=F (b+m)^2*F (b+n)*F b/(F (2*(b+m))*F m)
theorem term (b m n r:ℕ)(hn:n<m)(hr:r≤m):
    anti (b+m) (m-r)*(-1)^r/F r*moment b n r=
      factor b m n*((-1:ℚ)^r*(m.choose r:ℚ)*(test b m n).eval (r:ℚ)):=by
  rw [anti,chooseQ (show m-r≤b+m by omega),chooseQ (show m-r≤2*(b+m) by omega),chooseQ hr,test,
    eval_mul,eval_RP,eval_RP,show b+m-(m-r)=b+r by omega,
    show 2*(b+m)-(m-r)=2*b+m+r by omega,show 2*b+n+1+r+(m-n-1)=2*b+m+r by omega,
    show b+r+n=b+n+r by omega,show 2*b+n+1+r=2*b+n+r+1 by omega]
  unfold factor moment;field_simp [nz] <;>ring
theorem difference (P:ℚ[X])(m:ℕ)(hp:P.natDegree<m):
    ∑r∈range (m+1),(-1:ℚ)^r*(m.choose r:ℚ)*P.eval (r:ℚ)=0:=by
  have E:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp) (0:ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at E
  simp only [nsmul_one,zero_add,Pi.zero_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at E
  have s (r:ℕ)(hr:r≤m):(-1:ℚ)^m*(-1)^(m-r)=(-1)^r:=by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le hr
    rw [pow_add,Nat.add_sub_cancel_left,mul_assoc,←mul_pow];simp
  calc _=(-1:ℚ)^m*(∑r∈range (m+1),(-1:ℚ)^(m-r)*(m.choose r:ℚ)*P.eval (r:ℚ)):=by
         rw [mul_sum];apply sum_congr rfl;intro r hr;rw [←s r (by have :=mem_range.mp hr;omega)];ring
       _=0:=by rw [E,mul_zero]
theorem orthogonal (b m n:ℕ)(hn:n<m):projected b m n=0:=by
  have h:(test b m n).natDegree<m:=by
    unfold test;exact lt_of_le_of_lt natDegree_mul_le (by have a:=degree b n;have c:=degree (2*b+n+1) (m-n-1);omega)
  rw [projected,show (∑r∈range (m+1),anti (b+m) (m-r)*(-1)^r/F r*moment b n r)=
      factor b m n*(∑r∈range (m+1),(-1:ℚ)^r*(m.choose r:ℚ)*(test b m n).eval (r:ℚ)) by
    rw [mul_sum];apply sum_congr rfl;intro r hr;exact term b m n r hn (by have :=mem_range.mp hr;omega),
    difference _ _ h,mul_zero]
#print axioms orthogonal
end
end AdS4CFT3.MellinEvenKKOrthogonal
