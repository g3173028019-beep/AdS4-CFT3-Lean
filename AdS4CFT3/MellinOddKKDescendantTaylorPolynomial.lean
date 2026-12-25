import AdS4CFT3.MellinOddKKMarkedCollinearPolynomial
/-!
# The entire original physical descendant Taylor column is a polynomial

At descendant depth d, only spin s=max(0,J−2d) and above appears.
More strongly, after dividing by the common positive hypergeometric
envelope, the whole four-leg source is a single polynomial of degree
J−s≤2d in Taylor index n−s. The proof sums the exact marked-shell
identities, including their radial normalization. This is a statement
of the actual Mack/Barnes block at all n, not a finite sequence fit.
-/
namespace AdS4CFT3.MellinOddKKDescendantTaylorPolynomial
open Finset Polynomial
open MellinOddKKMarkedCollinearPolynomial (bare envelope mark normalized)
open MellinOddKKPhysicalWardSpinBand (projected physical evaluated)
open MellinOddKKBandLimitedDescendant (coeff)
open MellinOddKKDirichletNodeFunctional (B)
open MellinOddKKMarkedSpinTriangle (outer)
open MellinOddKKIntegerReplay (block radial)
open MellinOddKKIntegerAngular (denom)
open MellinOddKKDescendantFourLegFactor (scale)
open MellinOddKKChargeReadout (head₀ mag₀)
noncomputable section

theorem eval_fin {I:Type*} (s:Finset I) (f:I→ℚ[X]) (x:ℚ):
    (∑i∈s,f i).eval x=∑i∈s,(f i).eval x:=
  map_sum (evalRingHom x) f s

def marked (A T z:ℚ) (s J M D:ℕ):ℚ[X]:=
  ∑j∈range (min M (2*D)+1),∑k∈range (j+1),
     C (coeff M D j z*(j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0)*mark A s J M j k

theorem local_sum (A T z:ℚ) (M D n:ℕ):
    projected M D n z T A=
      ∑j∈range (min M (2*D)+1),∑k∈range (j+1),
        (coeff M D j z*(j.choose k:ℚ)*(-1:ℚ)^(j-k)*B T T k 0)*bare A M j k n:=by
  unfold projected
  apply sum_congr rfl;intro j hj
  by_cases H:n<M-j
  · rw [ite_eq_left H];symm;apply sum_eq_zero;intro k hk;simp [bare,H]
  · rw [ite_eq_right H]
    rw [mul_sum,sum_mul]
    apply sum_congr rfl;intro k hk
    unfold outer bare
    rw [ite_eq_right H];ring

theorem polynomial {A:ℚ} (hA:0<A) (T z:ℚ) (s J M D n:ℕ) (H:s≤M-2*D)
    (MJ:M≤J) (sn:s≤n):
    projected M D n z T A=envelope A s J n*(marked A T z s J M D).eval ((n-s:ℕ):ℚ):=by
  rw [local_sum];unfold marked
  simp only [eval_fin,eval_mul,eval_C,mul_sum]
  apply sum_congr rfl;intro j hj
  apply sum_congr rfl;intro k hk
  have I:=mem_range.mp hj;have K:=mem_range.mp hk
  rw [normalized hA s J M j k n (by omega) MJ (by omega) (by omega) sn];ring

theorem degree (A T z:ℚ) (s J M D:ℕ) (H:s≤M-2*D) (MJ:M≤J):
    (marked A T z s J M D).natDegree≤J-s:=by
  unfold marked
  apply natDegree_sum_le_of_forall_le;intro j hj
  apply natDegree_sum_le_of_forall_le;intro k hk
  apply (natDegree_C_mul_le ..).trans
  have I:=mem_range.mp hj;have K:=mem_range.mp hk
  exact MellinOddKKMarkedCollinearPolynomial.degree A s J M j k (by omega) MJ (by omega) (by omega)

/-- All n-independent factors in the physical four-leg source,
including the exact radial normalization and signed Mack scale. -/
def column (p i J d:ℕ):ℚ[X]:=
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let u:=A-1/2
  C (head₀ p i J*mag₀ A J d)*
    ∑r∈range (min d (J/2)+1),C (radial V J d r/denom J r*scale u A J r)*
      marked (A+d) (u+r) (A+r) (J-2*d) J (J-2*r) (d-r)

theorem full (p i J d n:ℕ) (H:J-2*d≤n):
    block p i J d n=
      envelope (((p+4+2*i:ℕ):ℚ)/2+(d:ℚ)) (J-2*d) J n*
        (column p i J d).eval ((n-(J-2*d):ℕ):ℚ):=by
  let V:ℤ:=(p:ℤ)+4+2*i;let A:ℚ:=(V:ℚ)/2;let u:=A-1/2;let s:=J-2*d
  have Apos:0<A+d:=by unfold A V;push_cast;positivity
  have Aeq:((p+4+2*i:ℕ):ℚ)/2+d=A+d:=by unfold A V;push_cast;ring
  rw [Aeq,evaluated];unfold physical column;dsimp only
  have U:(((V:ℚ)-1)/2)=u:=by unfold u A;ring
  rw [U]
  simp only [eval_mul,eval_C,eval_fin]
  let C₀:=head₀ p i J*mag₀ A J d
  let f:=fun r=>radial V J d r/denom J r*(scale u A J r*projected (J-2*r) (d-r) n (A+r) (u+r) (A+d))
  let g:=fun r=>radial V J d r/denom J r*scale u A J r*
    (marked (A+d) (u+r) (A+r) s J (J-2*r) (d-r)).eval ((n-s:ℕ):ℚ)
  change C₀*(∑r∈range (min d (J/2)+1),f r)=
    envelope (A+d) s J n*(C₀*(∑r∈range (min d (J/2)+1),g r))
  rw [mul_left_comm (envelope (A+d) s J n) C₀]
  congr 1;rw [mul_sum];apply sum_congr rfl;intro r hr
  have R:=mem_range.mp hr
  dsimp only [f,g]
  rw [polynomial Apos (u+r) (A+r) s J (J-2*r) (d-r) n (by unfold s;omega) (by omega) H]
  ring

theorem cap (p i J d:ℕ):(column p i J d).natDegree≤J-(J-2*d):=by
  unfold column;dsimp only
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_sum_le_of_forall_le;intro r hr
  apply (natDegree_C_mul_le ..).trans
  have R:=mem_range.mp hr
  exact degree _ _ _ (J-2*d) J (J-2*r) (d-r) (by omega) (by omega)

theorem depth_cap (p i J d:ℕ):(column p i J d).natDegree≤2*d:=
  (cap p i J d).trans (by omega)

#print axioms full
#print axioms depth_cap
end
end AdS4CFT3.MellinOddKKDescendantTaylorPolynomial
