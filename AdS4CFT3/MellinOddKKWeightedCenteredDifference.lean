import AdS4CFT3.MellinOddKKShiftedBetaMeasuredTilt
import AdS4CFT3.MellinOddKKBetaDifferenceParity
/-!
# Closed centered factors in an arbitrary weighted difference moment

Every mixed beta needed in the near-lower physical spin band
can be computed from only symmetric even moments. A polynomial
weight of degree b changes the second centered power from
n−k to n−k+b. The odd factors vanish exactly, not numerically.
The following formulas retain the original sign of each term.
-/
namespace AdS4CFT3.MellinOddKKWeightedCenteredDifference
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKDirichletNodeFunctional (node rule B)
open MellinOddKKCenteredBetaPair (pair linear finite_sum separated)
open MellinOddKKCenteredBetaMoments (even_moment odd_moment)
noncomputable section

def central (z:ℚ) (n:ℕ):ℚ:=
  if n%2=0 then poch (1/2) (n/2)/poch (z+1/2) (n/2) else 0

theorem central_exact {z:ℚ} (hz:0<z) (N n:ℕ) (H:n≤N):
    rule N z z (fun i=>(1-2*node i)^n)=central z n:=by
  unfold central
  split_ifs with E
  · conv_lhs=>rw [show n=2*(n/2) by omega]
    exact even_moment hz N (n/2) (by omega)
  · conv_lhs=>rw [show n=2*(n/2)+1 by omega]
    exact odd_moment hz N (n/2) (by omega)

def centeredWeighted (u v:ℚ) (n b:ℕ):ℚ:=
  (1/2:ℚ)^n*∑k∈range (n+1),(-1:ℚ)^(n-k)*(n.choose k:ℚ)*
    central u k*central v (n-k+b)

theorem exact {u v:ℚ} (hu:0<u) (hv:0<v) (N n b:ℕ) (H:n+b≤N):
    pair N u v (fun i j=>(node j-node i)^n*(1-2*node j)^b)=
      centeredWeighted u v n b:=by
  have F:(fun i j=>(node j-node i)^n*(1-2*node j)^b)=
      fun i j=>(1/2:ℚ)^n*∑k∈range (n+1),((-1:ℚ)^(n-k)*(n.choose k:ℚ))*
        ((1-2*node i)^k*(1-2*node j)^(n-k+b)):=by
    funext i j
    rw [show node j-node i=(1/2:ℚ)*((1-2*node i)+(-1:ℚ)*(1-2*node j)) by ring,
      mul_pow,add_pow,mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl;intro k hk
    rw [mul_pow,pow_add];ring
  rw [F,linear,finite_sum]
  unfold centeredWeighted
  congr 1
  apply sum_congr rfl;intro k hk
  have K:k≤n:=by have:=mem_range.mp hk;omega
  rw [linear,separated,central_exact hu N k (by omega),
    central_exact hv N (n-k+b) (by omega)]
  ring

theorem vanishes_if_odd (u v:ℚ) (n b:ℕ) (H:(n+b)%2≠0):
    centeredWeighted u v n b=0:=by
  unfold centeredWeighted
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro k hk
  have K:k≤n:=by have:=mem_range.mp hk;omega
  unfold central
  split_ifs with E F <;> first | omega | simp

#print axioms exact
#print axioms vanishes_if_odd
end
end AdS4CFT3.MellinOddKKWeightedCenteredDifference
