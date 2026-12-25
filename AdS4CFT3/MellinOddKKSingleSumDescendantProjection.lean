import AdS4CFT3.MellinOddKKDisplacementNormalizedPivot
import AdS4CFT3.MellinOddKKClosedCollinearInverse
import AdS4CFT3.MellinOddKKRationalPhysicalProjection
/-!
# Single finite normalized inverse of every actual descendant wave

The original closed collinear inverse, multiplied by the
physical lowest-wave envelope, is a signed finite Newton
coefficient. Strip the absent Taylor indices below the actual
lowest spin s. Each remaining inverse summand shares one
common scalar, with orders at most 2d in the physical band.
The result computes a coefficient in one sum rather than
recursively re-evaluating earlier pivots. Odd Taylor nodes
are evaluated exactly, not discarded as odd physical waves.
-/
namespace AdS4CFT3.MellinOddKKSingleSumDescendantProjection
open Finset
open MellinOddKKChargeReadout (a₀ head₀ block₀)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKClosedCollinearProjection (project linear)
open MellinOddKKClosedCollinearInverse (dual scalar normalization)
open MellinOddKKRationalDescendantCollinearExpansion (base low)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKDisplacementNormalizedColumn (observed)
open MellinOddKKDisplacementNormalizedPivot (normalized)
noncomputable section

def readout (A:ℚ) (J d L:ℕ):ℚ:=
  let s:=J-2*d;let N:=L-s
  if L<s then 0
  else if N=0 then observed A J d 0
  else scalar (A+d) s N*
    ∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*
       poch (2*(A+d+s)+x) (N-1)*observed A J d x

theorem projection (p i j d L:ℕ) :
    project (base (p:ℚ) i d) (normalized p i j d) L=readout (a₀ p+i) (2*j) d L:=by
  let A:=a₀ (p:ℚ)+i;let J:=2*j;let s:=J-2*d;let N:=L-s
  have A0:1/2<A+d:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) d,Nat.cast_nonneg (α:=ℚ) p]
  have B:base (p:ℚ) i d=A+d:=by unfold base A;ring
  have absent (n:ℕ) (hn:n<s):normalized p i j d n=0:=by
    unfold normalized
    change (if s≤n then kernel (A+d) s n*observed A J d (n-s) else 0)=0
    rw [ite_eq_right (by omega)]
  have active (x:ℕ):normalized p i j d (s+x)=kernel (A+d) s (s+x)*observed A J d x:=by
    unfold normalized
    change (if s≤s+x then kernel (A+d) s (s+x)*observed A J d (s+x-s) else 0)=_
    rw [ite_eq_left (by omega),show s+x-s=x by omega]
  unfold readout
  change project (base (p:ℚ) i d) (normalized p i j d) L=
    if L<s then 0 else if N=0 then observed A J d 0 else
      scalar (A+d) s N*∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*(A+d+s)+x) (N-1)*observed A J d x
  rw [B]
  by_cases H:L<s
  · rw [if_pos H];unfold project
    apply sum_eq_zero;intro x hx
    rw [absent x (by have:=mem_range.mp hx;omega),mul_zero]
  · rw [if_neg H]
    have LS:L=s+N:=by unfold N;omega
    unfold project
    rw [show L+1=s+(N+1) by omega,sum_range_add]
    have Z:(∑x∈range s,dual (A+d) x L*normalized p i j d x)=0:=by
      apply sum_eq_zero;intro x hx
      rw [absent x (mem_range.mp hx),mul_zero]
    rw [Z,zero_add]
    have E:(∑x∈range (N+1),dual (A+d) (s+x) L*normalized p i j d (s+x))=
        ∑x∈range (N+1),(dual (A+d) (s+x) (s+N)*kernel (A+d) s (s+x))*observed A J d x:=by
      apply sum_congr rfl;intro x hx
      rw [LS,active];ring
    rw [E]
    by_cases K:N=0
    · rw [if_pos K,K]
      simp [dual,kernel,poch]
    · rw [if_neg K,mul_sum]
      apply sum_congr rfl;intro x hx
      rw [normalization A0 s N x (by omega) (by have:=mem_range.mp hx;omega)]
      ring

theorem actual (p i j d L:ℕ) (hp:1<(p:ℚ)):
    transfer p i (2*j) d L=head₀ p i (2*j)*readout (a₀ p+i) (2*j) d L:=by
  rw [←MellinOddKKRationalPhysicalProjection.actual hp i (2*j) d]
  have H:block₀ p i (2*j) d=fun n=>head₀ p i (2*j)*normalized p i j d n:=by
    funext n
    rw [MellinOddKKDisplacementNormalizedPivot.normalized_exact,
      MellinOddKKDepthNormalizedPivot.normalized_exact]
  rw [H,linear,projection]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSingleSumDescendantProjection
