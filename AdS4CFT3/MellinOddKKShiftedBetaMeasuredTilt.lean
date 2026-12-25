import AdS4CFT3.MellinOddKKBetaShiftedDifference
/-!
# Actual finite beta shift as a weighted symmetric difference

Tilting the second symmetric beta by a nonnegative integer t
increases the required interpolation degree from n to n+t.
The original angular moment is therefore exactly a weighted
symmetric pair at that enlarged, still finite degree.
-/
namespace AdS4CFT3.MellinOddKKShiftedBetaMeasuredTilt
open Finset
open MellinOddKKDirichletNodeFunctional (node rule B power)
open MellinOddKKCenteredBetaPair (pair linear finite_sum separated)
open MellinOddKKBetaShiftedDifference (shifted)
noncomputable section

theorem measured (u v:ℚ) (n t:ℕ):
    pair (n+t) u v (fun i j=>(node j-node i)^n*node j^t)=
      ∑k∈range (n+1),(-1:ℚ)^k*(n.choose k:ℚ)*B u u k 0*B v v (n-k+t) 0:=by
  have F:(fun i j=>(node j-node i)^n*node j^t)=
      fun i j=>∑k∈range (n+1),((-1:ℚ)^k*(n.choose k:ℚ))*
        (node i^k*node j^(n-k+t)):=by
    funext i j
    rw [show node j-node i=(-1:ℚ)*node i+node j by ring,add_pow,sum_mul]
    apply sum_congr rfl;intro k hk
    rw [mul_pow,pow_add];ring
  rw [F,finite_sum]
  apply sum_congr rfl;intro k hk
  have K:k≤n:=by have:=mem_range.mp hk;omega
  rw [linear,separated,power (by omega:k≤n+t),power (by omega:n-k+t≤n+t)]
  ring

theorem exact {v:ℚ} (hv:0<v) (u:ℚ) (n t:ℕ):
    shifted u (v+t) v n=
      pair (n+t) u v (fun i j=>(node j-node i)^n*node j^t)/B v v t 0:=by
  rw [measured,MellinOddKKBetaShiftedDifference.tilted hv]

#print axioms exact
end
end AdS4CFT3.MellinOddKKShiftedBetaMeasuredTilt
