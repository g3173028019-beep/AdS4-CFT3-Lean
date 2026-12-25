import AdS4CFT3.MellinOddKKThreshold
import Mathlib.Algebra.Group.ForwardDiff
/-! # Exact inverse of three-dimensional scalar radial descendants

After factoring the common Barnes angular kernel, a scalar primary of
dimension D contributes 1/[d! (D−1/2)_d] at descendant depth d.
The explicit inverse below follows from the r-th finite difference of a
degree r−1 polynomial. It does not assume an OPE answer. -/
namespace AdS4CFT3.MellinOddKKInverse
open Real Finset Polynomial MellinOddKKSource MellinOddKKThreshold
noncomputable section
def k (B:ℝ)(j m:ℕ):ℝ:=Gamma (B+2*j)/(Gamma (B+j+m)*(m-j).factorial)
def l (B:ℝ)(i r:ℕ):ℝ:=(-1)^(r-i)*Gamma (B+i+r-1)/(Gamma (B+2*r-1)*(r-i).factorial)
def R (x:ℝ):ℕ→ℝ[X]
  | 0=>1
  | q+1=>(X+C (x+q))*R x q
theorem de (x:ℝ)(q:ℕ):(R x q).natDegree≤q:=by
  induction q with
  | zero=>simp [R]
  | succ q ih=>
    rw [R];have v:(X+C (x+q)).natDegree≤1:=by compute_degree
    exact natDegree_mul_le.trans (by omega)
theorem ev (x y:ℝ)(q:ℕ):(R x q).eval y=rising q (x+y):=by
  induction q with
  | zero=>simp [R,rising]
  | succ q ih=>rw [R,eval_mul,eval_add,eval_X,eval_C,ih,rising];ring
theorem killed (P:ℝ[X])(n:ℕ)(h:P.natDegree<n):
    ∑i∈range (n+1),(-1:ℝ)^(n-i)*(n.choose i:ℝ)*P.eval (i:ℝ)=0:=by
  have q:=congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at q
  simpa only [nsmul_one,zero_add,Pi.zero_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] using q
def factor (B:ℝ)(j N:ℕ):ℝ:=Gamma (B+2*j)/(Gamma (B+2*(j+N)-1)*N.factorial)
theorem term (B:ℝ)(hB:1<B)(j N i:ℕ)(hN:0<N)(hi:i≤N):
    l B (j+i) (j+N)*k B j (j+i)=factor B j N*((-1:ℝ)^(N-i)*(N.choose i:ℝ)*(R (B+2*j) (N-1)).eval (i:ℝ)):=by
  have pos:0<B+2*(j:ℝ)+i:=by linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) i]
  have z:=positive_shift pos (N-1)
  rw [Nat.cast_sub (show 1≤N by omega),Nat.cast_one] at z
  unfold l k factor;rw [Nat.add_sub_add_left,Nat.add_sub_cancel_left,Nat.cast_choose ℝ hi,ev]
  push_cast
  rw [show B+(j+i)+(j+N)-1=B+2*j+i+((N:ℝ)-1) by ring,z,show B+j+(j+i)=B+2*j+i by ring]
  field_simp [(Gamma_pos_of_pos pos).ne',(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _):((N.factorial:ℝ)≠0))] <;>ring
theorem orth (B:ℝ)(hB:1<B)(j N:ℕ):
    ∑i∈range (N+1),l B (j+i) (j+N)*k B j (j+i)=if N=0 then 1 else 0:=by
  cases N with
  | zero=>
    have h:0<B+2*(j:ℝ)-1:=by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have q:0<B+2*(j:ℝ):=by linarith
    simp only [zero_add,Nat.add_zero,Nat.sub_self,l,k,sum_range_one,Nat.factorial_zero,if_true,
      Nat.cast_one,mul_one,pow_zero,one_mul]
    rw [show B+j+j=B+2*j by ring]
    simp [(Gamma_pos_of_pos q).ne',(Gamma_pos_of_pos h).ne']
  | succ n=>
    rw [if_neg (by omega)]
    have u:(∑i∈range (n+1+1),l B (j+i) (j+(n+1))*k B j (j+i))=
        factor B j (n+1)*∑i∈range (n+1+1),(-1:ℝ)^(n+1-i)*((n+1).choose i:ℝ)*(R (B+2*j) n).eval (i:ℝ):=by
      rw [mul_sum];apply sum_congr rfl;intro i hi
      exact term B hB j (n+1) i (by omega) (by have :=mem_range.mp hi;omega)
    rw [u,killed (R (B+2*j) n) (n+1) (Nat.lt_succ_of_le (de _ _)),mul_zero]
def K (B:ℝ)(f:ℕ→ℝ)(m:ℕ):ℝ:=∑j∈range (m+1),k B j m*f j
def L (B:ℝ)(f:ℕ→ℝ)(r:ℕ):ℝ:=∑i∈range (r+1),l B i r*f i
theorem mask (q i:ℕ)(hi:i≤q)(f:ℕ→ℝ):
    (∑j∈range (i+1),f j)=∑j∈range (q+1),if j ≤ i then f j else 0:=by
  rw [←Finset.sum_filter]
  congr 1;ext j;simp;omega
theorem col (B:ℝ)(hB:1<B)(j r:ℕ)(hj:j≤r):
    (∑i∈range (r+1),if j ≤ i then l B i r*k B j i else 0)=if j=r then 1 else 0:=by
  obtain ⟨N,rfl⟩:=Nat.exists_eq_add_of_le hj
  rw [show j+N+1=j+(N+1) by omega,sum_range_add]
  have z:(∑i∈range j,if j ≤ i then l B i (j+N)*k B j i else 0)=0:=by
    apply sum_eq_zero;intro i hi;rw [if_neg (by have :=mem_range.mp hi;omega)]
  rw [z,zero_add];simp only [Nat.le_add_right,if_true,orth B hB]
  by_cases h:N=0
  · subst N;simp
  · have z:j≠j+N:=by omega
    simp [h,z]
theorem inverse (B:ℝ)(hB:1<B)(f:ℕ→ℝ)(r:ℕ):L B (K B f) r=f r:=by
  have s:(L B (K B f) r)=∑i∈range (r+1),∑j∈range (r+1),(if j ≤ i then l B i r*k B j i else 0)*f j:=by
    unfold L K;apply sum_congr rfl;intro i hi
    rw [mask r i (by have :=mem_range.mp hi;omega),mul_sum]
    apply sum_congr rfl;intro j _;split_ifs <;>ring
  rw [s,sum_comm];simp_rw [←sum_mul]
  calc
    _=∑j∈range (r+1),(if j=r then (1:ℝ) else 0)*f j:=by
      apply sum_congr rfl;intro j hj;rw [col B hB j r (by have :=mem_range.mp hj;omega)]
    _=_:=by simp [ite_mul]
#print axioms inverse
end
end AdS4CFT3.MellinOddKKInverse
