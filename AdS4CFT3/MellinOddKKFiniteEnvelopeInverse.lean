import AdS4CFT3.MellinOddKKSingleSumDescendantProjection
/-!
# Finite inverse on a single physical collinear envelope

Every marked radial shell has the same lower collinear spin
s, with its own marked-polynomial denominator. The exact
closed dual times the unit collinear kernel factors into one
common scalar and a signed finite Newton difference. This
independent envelope identity allows shell pruning *before*
numerical projection, rather than after a full-block sum.
-/
namespace AdS4CFT3.MellinOddKKFiniteEnvelopeInverse
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKClosedCollinearInverse (dual scalar normalization)
noncomputable section

def column (A:ℚ) (s:ℕ) (f:ℕ→ℚ) (n:ℕ):ℚ:=if s≤n then kernel A s n*f (n-s) else 0

def inverse (A:ℚ) (s L:ℕ) (f:ℕ→ℚ):ℚ:=
  let N:=L-s
  if L<s then 0
  else if N=0 then f 0
  else scalar A s N*∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*(A+s)+x) (N-1)*f x

theorem exact {A:ℚ} (hA:1/2<A) (s L:ℕ) (f:ℕ→ℚ):
    project A (column A s f) L=inverse A s L f:=by
  let N:=L-s
  unfold inverse
  dsimp only
  change project A (column A s f) L=if L<s then 0 else if N=0 then f 0 else
    scalar A s N*∑x∈range (N+1),(-1:ℚ)^(N-x)*(N.choose x:ℚ)*poch (2*(A+s)+x) (N-1)*f x
  by_cases H:L<s
  · rw [if_pos H];unfold project
    apply sum_eq_zero;intro x hx
    rw [column,ite_eq_right (by have:=mem_range.mp hx;omega),mul_zero]
  · rw [if_neg H]
    have LS:L=s+N:=by unfold N;omega
    unfold project
    rw [show L+1=s+(N+1) by omega,sum_range_add]
    have Z:(∑x∈range s,dual A x L*column A s f x)=0:=by
      apply sum_eq_zero;intro x hx
      rw [column,ite_eq_right (by have:=mem_range.mp hx;omega),mul_zero]
    rw [Z,zero_add]
    have E:(∑x∈range (N+1),dual A (s+x) L*column A s f (s+x))=
        ∑x∈range (N+1),(dual A (s+x) (s+N)*kernel A s (s+x))*f x:=by
      apply sum_congr rfl;intro x hx
      rw [LS,column,ite_eq_left (by omega),show s+x-s=x by omega];ring
    rw [E]
    by_cases K:N=0
    · rw [if_pos K,K];simp [dual,kernel,poch]
    · rw [if_neg K,mul_sum]
      apply sum_congr rfl;intro x hx
      rw [normalization hA s N x (by omega) (by have:=mem_range.mp hx;omega)]
      ring

#print axioms exact
end
end AdS4CFT3.MellinOddKKFiniteEnvelopeInverse
