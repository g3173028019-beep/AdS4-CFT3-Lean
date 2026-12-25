import AdS4CFT3.MellinOddKKCollinearSourceRecovery
import AdS4CFT3.MellinOddKKLeadingBarnesSource
/-!
# The true angular reflection acts with (−1)^J on each collinear block

This uses the finite beta functional for the rational positive
parameter A+J. It proves the signed finite Chu identity by
expanding (1−x)^m, then interchanges two finite, triangular sums.
The result applies to arbitrary projected coefficient data.
-/
namespace AdS4CFT3.MellinOddKKCollinearDirectCrossing
open Finset
open MellinOddKKCompositionQuadrature (poch prune)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCollinearSourceRecovery (expand)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKDirichletNodeFunctional (B rule node power mixed)
noncomputable section

theorem symmetric_chu {a:ℚ} (H:0<a) (m:ℕ):
    (∑i∈range (m+1),(-1:ℚ)^i*(m.choose i:ℚ)*poch a i/poch (2*a) i)=
      poch a m/poch (2*a) m:=by
  have F:(fun l:ℕ=>(1-node l)^m)=
      ∑i∈range (m+1),((-1:ℚ)^i*(m.choose i:ℚ)) • (fun l:ℕ=>(node l)^i):=by
    funext l;change (1-node l)^m=_
    rw [show 1-node l= -node l+1 by ring,add_pow]
    simp only [one_pow,mul_one,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum_congr rfl;intro i hi;rw [neg_pow (node l) i];ring
  have K:=mixed (show 0<a+a by linarith) m 0 m (by omega)
  simp only [pow_zero,one_mul] at K
  rw [F,map_sum] at K;simp only [map_smul,smul_eq_mul] at K
  have D (i:ℕ) (hi:i∈range (m+1)):rule m a a (fun l=>(node l)^i)=poch a i/poch (2*a) i:=by
    rw [power (by have:=mem_range.mp hi;omega:i≤m)];simp [B,poch,two_mul]
  calc
    _=∑i∈range (m+1),((-1:ℚ)^i*(m.choose i:ℚ))*rule m a a (fun l=>(node l)^i) :=by
      apply sum_congr rfl;intro i hi;rw [D i hi];ring
    _=B a a 0 m:=K
    _=_:=by simp [B,poch,two_mul]

def flip (A:ℚ) (n k:ℕ):ℚ:=(-1:ℚ)^k*poch (A+k) (n-k)/(n-k).factorial

theorem tested {A:ℚ} (hA:0<A) (j m i:ℕ) (hi:i≤m):
    flip A (j+m) (j+i)*kernel A j (j+i)=
      ((-1:ℚ)^j*poch (A+j) m/m.factorial)*
        ((-1:ℚ)^i*(m.choose i:ℚ)*poch (A+j) i/poch (2*(A+j)) i):=by
  let U:=A+j
  have R:poch (2*U) i≠0:=(positive (by dsimp [U];positivity) _).ne'
  have E:poch U m=poch U i*poch (U+i) (m-i):=by rw [←append,Nat.add_sub_of_le hi]
  rw [kernel,if_pos (by omega),flip,pow_add,show j+m-(j+i)=m-i by omega,show j+i-j=i by omega,
    Nat.cast_choose ℚ hi];push_cast
  rw [show A+((j:ℚ)+i)=U+i by unfold U;ring]
  change _=((-1:ℚ)^j*poch U m/m.factorial)*
    ((-1:ℚ)^i*((m.factorial:ℚ)/(i.factorial*(m-i).factorial))*poch U i/poch (2*U) i)
  rw [E];field_simp [R,show (m.factorial:ℚ)≠0 by positivity,
    show (i.factorial:ℚ)≠0 by positivity,show ((m-i).factorial:ℚ)≠0 by positivity] <;> ring

theorem column {A:ℚ} (hA:0<A) (j n:ℕ):
    reflect A (kernel A j) n=(-1:ℚ)^j*kernel A j n:=by
  by_cases hj:j≤n
  · obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hj
    unfold reflect
    change (∑k∈range (j+m+1),flip A (j+m) k*kernel A j k)=_
    rw [show j+m+1=j+(m+1) by omega,sum_range_add]
    have Z:(∑k∈range j,flip A (j+m) k*kernel A j k)=0:=by
      apply sum_eq_zero;intro k hk;simp [kernel,show ¬j≤k by have:=mem_range.mp hk;omega]
    rw [Z,zero_add,sum_congr rfl (fun i hi=>tested hA j m i (by have:=mem_range.mp hi;omega)),
      ←mul_sum,symmetric_chu (by positivity:0<A+j),kernel,if_pos (by omega),show j+m-j=m by omega]
    ring
  · unfold reflect
    rw [sum_eq_zero, kernel,if_neg hj,mul_zero]
    intro k hk;simp [kernel,show ¬j≤k by have:=mem_range.mp hk;omega]

theorem reflected {A:ℚ} (hA:0<A) (f:ℕ→ℚ):
    reflect A (expand A f)=expand A (fun j=>(-1:ℚ)^j*f j):=by
  funext n
  have extend (k:ℕ) (h:k≤n):expand A f k=∑j∈range (n+1),f j*kernel A j k:=by
    unfold expand;apply (prune _ h ?_).symm
    intro j hj hN;simp [kernel,show ¬j≤k by omega]
  change (∑k∈range (n+1),flip A n k*expand A f k)=_
  calc
    _=∑k∈range (n+1),∑j∈range (n+1),f j*(flip A n k*kernel A j k):=by
      apply sum_congr rfl;intro k hk;rw [extend k (by have:=mem_range.mp hk;omega),mul_sum]
      apply sum_congr rfl;intro j hj;ring
    _=∑j∈range (n+1),f j*reflect A (kernel A j) n:=by
      rw [sum_comm];apply sum_congr rfl;intro j hj;rw [←mul_sum];rfl
    _=_:=by
      unfold expand;apply sum_congr rfl;intro j hj;rw [column hA];ring

#print axioms reflected
end
end AdS4CFT3.MellinOddKKCollinearDirectCrossing
