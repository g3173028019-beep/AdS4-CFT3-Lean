import AdS4CFT3.MellinOddKKCenteredBetaMoments
import AdS4CFT3.MellinOddKKPhysicalEvenCollinearExpansion
/-!
# Exact finite difference moment of two symmetric beta rules

The original lowest-wave marked shell at displacement zero
contains a two-beta difference. Center each variable at 1/2
before binomial expansion. The physical lower even band then
uses precisely the proved even centered moments; every odd
central moment vanishes by its genuine finite convolution.
-/
namespace AdS4CFT3.MellinOddKKCenteredBetaPair
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (rule node B power)
open MellinOddKKCenteredBetaMoments (even_moment odd_moment half_factorial)
noncomputable section

def pair (n:ℕ) (u v:ℚ) (f:ℕ→ℕ→ℚ):ℚ:=
  rule n u u (fun i=>rule n v v (fun j=>f i j))

theorem linear (n:ℕ) (u v c:ℚ) (f:ℕ→ℕ→ℚ):
    pair n u v (fun i j=>c*f i j)=c*pair n u v f:=by
  unfold pair
  have E:(fun i=>rule n v v (fun j=>c*f i j))=c • (fun i=>rule n v v (f i)):=by
    funext i;exact (rule n v v).map_smul c (f i)
  rw [E,map_smul,smul_eq_mul]

theorem finite_sum {I:Type*} (n:ℕ) (u v:ℚ) (S:Finset I) (f:I→ℕ→ℕ→ℚ):
    pair n u v (fun i j=>∑k∈S,f k i j)=∑k∈S,pair n u v (f k):=by
  unfold pair
  have E:(fun i=>rule n v v (fun j=>∑k∈S,f k i j))=
      ∑k∈S,(fun i=>rule n v v (f k i)):=by
    funext i
    have T:(fun j=>∑k∈S,f k i j)=∑k∈S,f k i:=by
      funext j
      rw [Finset.sum_apply]
    rw [T,map_sum,Finset.sum_apply]
  rw [E,map_sum]

theorem separated (n:ℕ) (u v:ℚ) (f g:ℕ→ℚ):
    pair n u v (fun i j=>f i*g j)=rule n u u f*rule n v v g:=by
  unfold pair
  have H:(fun i=>rule n v v (fun j=>f i*g j))=
      (rule n v v g) • f:=by
    funext i
    have T:rule n v v (fun j=>f i*g j)=f i*rule n v v g:=(rule n v v).map_smul (f i) g
    rw [T];simp only [Pi.smul_apply,smul_eq_mul];ring
  rw [H,map_smul,smul_eq_mul,mul_comm]

def difference (u v:ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u u k 0*B v v (n-k) 0

theorem measured (u v:ℚ) (n:ℕ):
    pair n u v (fun i j=>(node j-node i)^n)=difference u v n:=by
  have F:(fun i j=>(node j-node i)^n)=
      fun i j=>∑k∈range (n+1),((-1:ℚ)^k*(n.choose k:ℚ))*(node i^k*node j^(n-k)):=by
    funext i j
    rw [show node j-node i= (-1:ℚ)*node i+node j by ring,add_pow]
    apply sum_congr rfl;intro k hk
    rw [mul_pow];ring
  rw [F,finite_sum];unfold difference
  apply sum_congr rfl;intro k hk
  have K:k≤n:=by have:=mem_range.mp hk;omega
  rw [linear,separated,power K,power (by omega:n-k≤n)]
  ring

theorem center_expansion (u v:ℚ) (n:ℕ):
    difference u v n=(1/2:ℚ)^n*∑k∈range (n+1),
      (-1:ℚ)^(n-k)*(n.choose k:ℚ)*
      rule n u u (fun i=>(1-2*node i)^k)*
      rule n v v (fun j=>(1-2*node j)^(n-k)):=by
  rw [←measured]
  have F:(fun i j=>(node j-node i)^n)=fun i j=>(1/2:ℚ)^n*
     ((1-2*node i)+ -(1-2*node j))^n:=by
    funext i j
    -- The exact scalar difference is half the difference of centered nodes.
    rw [←mul_pow]
    congr 1;ring
  rw [F,linear]
  have E:(fun i j=>((1-2*node i)+ -(1-2*node j))^n)=
      fun i j=>∑k∈range (n+1),((-1:ℚ)^(n-k)*(n.choose k:ℚ))*
        ((1-2*node i)^k*(1-2*node j)^(n-k)):=by
    funext i j
    rw [show (1-2*node i)+ -(1-2*node j)=(1-2*node i)+(-1:ℚ)*(1-2*node j) by ring,add_pow]
    apply sum_congr rfl;intro k hk;rw [mul_pow];ring
  rw [E,finite_sum]
  congr 1
  apply sum_congr rfl;intro k hk
  rw [linear,separated];ring

theorem even_reduced {u v:ℚ} (hu:0<u) (hv:0<v) (D:ℕ):
    difference u v (2*D)=(1/4:ℚ)^D*∑k∈range (D+1),
      ((2*D).choose (2*k):ℚ)*
      (poch (1/2) k/poch (u+1/2) k)*
      (poch (1/2) (D-k)/poch (v+1/2) (D-k)):=by
  rw [center_expansion,pow_mul]
  norm_num only [show (1/2:ℚ)^2=1/4 by norm_num]
  congr 1
  rw [MellinOddKKPhysicalEvenCollinearExpansion.even_sum]
  · apply sum_congr rfl;intro k hk
    have K:k≤D:=by have:=mem_range.mp hk;omega
    rw [show 2*D-2*k=2*(D-k) by omega,even_moment hu _ k (by omega),
      even_moment hv _ (D-k) (by omega),pow_mul]
    norm_num
  · intro k hk
    have H:2*k+1≤2*D:=by omega
    rw [odd_moment hu (2*D) k H]
    simp

#print axioms even_reduced
end
end AdS4CFT3.MellinOddKKCenteredBetaPair
