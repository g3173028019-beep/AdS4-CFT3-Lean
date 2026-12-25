import AdS4CFT3.MellinOddKKBalancedBetaSaalschuetz
/-!
# One contiguous relation for the terminating physical beta contraction

A neighboring radial wave has the second numerator parameter
decreased by one but retains the same denominator rising
ladder. The elementary Pochhammer contiguous difference and
one binomial reindex give a shorter terminating balanced
contraction at the shifted parameters. No convergence or
external hypergeometric continuation is assumed.
-/
namespace AdS4CFT3.MellinOddKKContiguousTerminatingBeta
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKDirichletNodeFunctional (B)
noncomputable section

def series (u b c f:ℚ) (n:ℕ):ℚ:=
  ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*(poch u k*poch b k)/(poch c k*poch f k)

theorem first (a:ℚ) (k:ℕ):poch a (k+1)=a*poch (a+1) k:=by
  rw [show k+1=1+k by omega,append];norm_num [poch]

theorem difference (b:ℚ) (k:ℕ):poch (b-1) (k+1)=poch b (k+1)-(k+1:ℕ)*poch b k:=by
  rw [first,show b-1+1=b by ring,show poch b (k+1)=(b+k)*poch b k by rfl]
  push_cast;ring

theorem shift (u b c f:ℚ) (n:ℕ):
    series u (b-1) c f (n+1)=series u b c f (n+1)+
      ((n+1:ℕ):ℚ)*u/(c*f)*series (u+1) b (c+1) (f+1) n:=by
  let F (v:ℚ) (k:ℕ):ℚ:=(-1:ℚ)^k*((n+1).choose k:ℚ)*(poch u k*poch v k)/(poch c k*poch f k)
  unfold series
  change (∑k∈range (n+1+1),F (b-1) k)=
    (∑k∈range (n+1+1),F b k)+((n+1:ℕ):ℚ)*u/(c*f)*
      ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*(poch (u+1) k*poch b k)/(poch (c+1) k*poch (f+1) k)
  rw [sum_range_succ' (F (b-1)) (n+1),sum_range_succ' (F b) (n+1),mul_sum]
  have Z (v:ℚ):F v 0=1:=by norm_num [F,poch]
  rw [Z,Z,add_right_comm _ 1 _,←sum_add_distrib]
  congr 1
  apply sum_congr rfl;intro k hk
  unfold F
  have K:k≤n:=by have:=mem_range.mp hk;omega
  -- Cancel the coefficient of the original unshifted k+1 term.
  have C:((n+1).choose (k+1):ℚ)*((k+1:ℕ):ℚ)=
      ((n+1:ℕ):ℚ)*(n.choose k:ℚ):=by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [difference,show poch u (k+1)=u*poch (u+1) k by exact first u k,
    show poch c (k+1)=c*poch (c+1) k by exact first c k,
    show poch f (k+1)=f*poch (f+1) k by exact first f k]
  rw [pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination (norm:=ring) ((-1:ℚ)^k*u*poch (u+1) k*poch b k*
    c⁻¹*f⁻¹*(poch (c+1) k)⁻¹*(poch (f+1) k)⁻¹)*C

theorem beta (u v b w:ℚ) (n:ℕ):
    series u b (u+v) (b+w) n=
      ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u v k 0*B b w k 0:=by
  unfold series B
  simp only [poch,mul_one,Nat.add_zero]
  apply sum_congr rfl;intro k hk;ring

#print axioms shift
end
end AdS4CFT3.MellinOddKKContiguousTerminatingBeta
