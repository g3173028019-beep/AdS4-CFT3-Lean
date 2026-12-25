import AdS4CFT3.MellinOddKKBalancedBetaAdmissible
/-!
# Transform a finite beta moment between its two binomial forms

The terminating balanced radial sum follows by integrating the
same degree-n polynomial in two equivalent expansions:
(1−x t)^n and ((1−t)+(1−x)t)^n. Both are algebraic finite beta
moments. This is the exact finite Pfaff transformation needed
for the lowest-spin physical descendant, including the signed
auxiliary parameters.
-/
namespace AdS4CFT3.MellinOddKKBalancedBetaTransform
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (B rule node power)
open MellinOddKKBalancedBetaAdmissible (mixed alternating)
noncomputable section

def left (u v x:ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u v k 0*x^k

def right (u v x:ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),(n.choose k:ℚ)*B u v k (n-k)*(1-x)^k

theorem left_rule (u v x:ℚ) (n:ℕ):
    rule n u v (fun i=>(1-x*node i)^n)=left u v x n:=by
  have F:(fun i=>(1-x*node i)^n)=
      ∑k∈range (n+1),((-1:ℚ)^k*(n.choose k:ℚ)*x^k) • (fun i=>node i^k):=by
    funext i
    rw [show 1-x*node i= (-1:ℚ)*x*node i+1 by ring,add_pow]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_pow,mul_one,mul_pow]
    apply sum_congr rfl;intro k hk;ring
  rw [F,map_sum];unfold left
  apply sum_congr rfl;intro k hk
  rw [map_smul,power (by have:=mem_range.mp hk;omega),smul_eq_mul]
  ring

theorem right_rule {u v:ℚ} (H:poch (u+v) n≠0) (x:ℚ):
    rule n u v (fun i=>(1-x*node i)^n)=right u v x n:=by
  have F:(fun i=>(1-x*node i)^n)=
      ∑k∈range (n+1),((n.choose k:ℚ)*(1-x)^k) •
        (fun i=>node i^k*(1-node i)^(n-k)):=by
    funext i
    rw [show 1-x*node i=(1-x)*node i+(1-node i) by ring,add_pow]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
    apply sum_congr rfl;intro k hk;ring
  rw [F,map_sum];unfold right
  apply sum_congr rfl;intro k hk
  rw [map_smul,mixed n k (n-k) H (by have:=mem_range.mp hk;omega),smul_eq_mul]
  ring

theorem exact {u v:ℚ} (n:ℕ) (H:poch (u+v) n≠0) (x:ℚ):
    left u v x n=right u v x n:=by rw [←left_rule,right_rule H]

/-- Apply a second independently admissible finite beta moment
to the same exact polynomial identity. -/
theorem balanced_moment {u v b c:ℚ} (n:ℕ)
    (H:poch (u+v) n≠0) (K:poch (b+c) n≠0):
    (∑j∈range (n+1),(-1:ℚ)^j*(n.choose j:ℚ)*B u v j 0*B b c j 0)=
      ∑j∈range (n+1),(n.choose j:ℚ)*B u v j (n-j)*B b c 0 j:=by
  have E:(fun i=>left u v (node i) n)=(fun i=>right u v (node i) n):=funext (fun i=>exact n H (node i))
  have L:rule n b c (fun i=>left u v (node i) n)=
      ∑j∈range (n+1),(-1:ℚ)^j*(n.choose j:ℚ)*B u v j 0*B b c j 0:=by
    have F:(fun i=>left u v (node i) n)=
        ∑j∈range (n+1),((-1:ℚ)^j*(n.choose j:ℚ)*B u v j 0) • (fun i=>node i^j):=by
      funext i;simp [left,Finset.sum_apply,smul_eq_mul]
    rw [F,map_sum]
    apply sum_congr rfl;intro j hj
    rw [map_smul,power (by have:=mem_range.mp hj;omega),smul_eq_mul]
  have R:rule n b c (fun i=>right u v (node i) n)=
      ∑j∈range (n+1),(n.choose j:ℚ)*B u v j (n-j)*B b c 0 j:=by
    have F:(fun i=>right u v (node i) n)=
        ∑j∈range (n+1),((n.choose j:ℚ)*B u v j (n-j)) • (fun i=>(1-node i)^j):=by
      funext i;simp [right,Finset.sum_apply,smul_eq_mul]
    rw [F,map_sum]
    apply sum_congr rfl;intro j hj
    have J:j≤n:=by have:=mem_range.mp hj;omega
    have T:rule n b c (fun i=>(1-node i)^j)=B b c 0 j:=by
      simpa only [pow_zero,one_mul] using mixed n 0 j K (by omega)
    rw [map_smul,T,smul_eq_mul]
  rw [←L,E,R]

#print axioms balanced_moment
end
end AdS4CFT3.MellinOddKKBalancedBetaTransform
