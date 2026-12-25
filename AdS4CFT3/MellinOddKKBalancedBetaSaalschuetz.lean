import AdS4CFT3.MellinOddKKBalancedBetaTransform
import AdS4CFT3.MellinOddKKPrimaryAngularNormalization
/-!
# Exact terminating balanced finite beta contraction

The second complementary beta parameter is fixed to 1−v−n.
Finite reflection then pairs its k-length rising product with
the complementary (n−k)-length rising factor of the first
moment. This is the terminating Pfaff–Saalschuetz evaluation
required by the actual physical lowest-wave radial sum.
All denominators are handled by explicit finite admissibility;
no infinite hypergeometric series or positivity extrapolation.
-/
namespace AdS4CFT3.MellinOddKKBalancedBetaSaalschuetz
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (reflected positive)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKBalancedBetaAdmissible (alternating below_nonzero)
noncomputable section

theorem complementary (v:ℚ) (n k:ℕ) (K:k≤n):
    poch v (n-k)*poch (1-v-n) k=(-1:ℚ)^k*poch v n:=by
  have E:1-v-n=1-(v+((n-k:ℕ):ℚ))-k:=by rw [Nat.cast_sub K];ring
  rw [E,reflected]
  calc
    _=(-1:ℚ)^k*(poch v (n-k)*poch (v+((n-k:ℕ):ℚ)) k):=by ring
    _=_:=by rw [←append,Nat.sub_add_cancel K]

theorem exact {u v b:ℚ} (n:ℕ)
    (H:poch (u+v) n≠0) (K:poch (b+(1-v-n)) n≠0):
    (∑j∈range (n+1),(-1:ℚ)^j*(n.choose j:ℚ)*B u v j 0*B b (1-v-n) j 0)=
      poch v n/poch (u+v) n*
        (poch (b+(1-v-n)-u) n/poch (b+(1-v-n)) n):=by
  let w:ℚ:=1-v-n
  rw [MellinOddKKBalancedBetaTransform.balanced_moment n H K]
  have E:b+w=u+(b+w-u):=by ring
  calc
    _=(poch v n/poch (u+v) n)*
        ∑j∈range (n+1),(-1:ℚ)^j*(n.choose j:ℚ)*B u (b+w-u) j 0:=by
      rw [mul_sum]
      apply sum_congr rfl;intro j hj
      have J:j≤n:=by have:=mem_range.mp hj;omega
      unfold B
      simp only [Nat.add_sub_of_le J,Nat.zero_add,Nat.add_zero,poch,mul_one,one_mul]
      rw [←E]
      change (n.choose j:ℚ)*(poch u j*poch v (n-j)/poch (u+v) n)*
        (poch w j/poch (b+w) j)=_
      rw [show (n.choose j:ℚ)*(poch u j*poch v (n-j)/poch (u+v) n)*
        (poch w j/poch (b+w) j)=
        (n.choose j:ℚ)*poch u j*(poch v (n-j)*poch w j)/
          (poch (u+v) n*poch (b+w) j) by ring,complementary v n j J]
      ring
    _=_:=by
      have Z:poch (u+(b+w-u)) n≠0:=by rw [←E];exact K
      rw [alternating n Z]
      unfold B
      simp only [Nat.zero_add,poch,one_mul]
      rw [←E]

/-- Specialized terminating balanced ratio appearing after the
absolute physical lowest-wave normalization is stripped. -/
theorem physical_ratio {A:ℚ} (hA:1/2<A) (J d:ℕ) (H:2*d≤J):
    (∑r∈range (d+1),(-1:ℚ)^r*(d.choose r:ℚ)*
      B (A-1/2) (1-A-d) r 0*B (1/2-A-J) A r 0)=
      (poch A d/poch (1/2) d)*(poch (A+J-d) d/poch (J+1/2-d) d):=by
  have J0:(2:ℚ)*d≤J:=by exact_mod_cast H
  have P:poch (1/2-d) d≠0:=by
    rw [show (1/2:ℚ)-d=1-(1/2)-d by ring,reflected]
    exact mul_ne_zero (by positivity) (positive (by norm_num) _).ne'
  have Q:poch (1/2-J) d≠0:=by
    rw [show (1/2:ℚ)-J=1-(J+1/2-d)-d by ring,reflected]
    exact mul_ne_zero (by positivity) (positive (by linarith [Nat.cast_nonneg (α:=ℚ) d]) _).ne'
  have W:1-(1-A-d)-d=A:=by ring
  have U:(A-1/2)+(1-A-d)=1/2-d:=by ring
  have V:(1/2-A-J)+A=1/2-J:=by ring
  have E:=exact (u:=A-1/2) (v:=1-A-d) (b:=1/2-A-J) d
      (by rw [U];exact P) (by rw [W,V];exact Q)
  rw [W,U,V] at E
  rw [E]
  rw [reflected A d,show (1/2:ℚ)-d=1-1/2-d by ring,reflected (1/2:ℚ) d,
    show (1/2:ℚ)-J-(A-1/2)=1-(A+J-d)-d by ring,
    reflected (A+J-d) d,show (1/2:ℚ)-J=1-(J+1/2-d)-d by ring,reflected (J+1/2-d) d]
  have N:(-1:ℚ)^d≠0:=by positivity
  field_simp [N] <;> ring

#print axioms exact
#print axioms physical_ratio
end
end AdS4CFT3.MellinOddKKBalancedBetaSaalschuetz
