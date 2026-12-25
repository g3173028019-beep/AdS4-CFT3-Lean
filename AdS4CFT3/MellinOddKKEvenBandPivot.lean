import AdS4CFT3.MellinOddKKPhysicalEvenCollinearExpansion
import AdS4CFT3.MellinOddKKExecutableProjectedRows
/-!
# Executable physical even-band projector without any odd Taylor node

To compute one of the at most d+1 actual even collinear weights,
invert only the tiny triangular even band beginning at 2 max(0,j−d).
The correctness theorem uses the globally proved even-column
identity and finite unit-diagonal kernel, so the omitted odd nodes
are not approximated. This is useful for the deepest scalar and
low-spin rows of the known odd-KK optical cut.
-/
namespace AdS4CFT3.MellinOddKKEvenBandPivot
open Finset
open MellinOddKKPhysicalCollinearKernel (kernel)
open MellinOddKKCompositionQuadrature (prune poch)
open MellinOddKKPhysicalEvenCollinearExpansion (physical_even)
open MellinOddKKRationalDescendantCollinearExpansion (base weight low)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKChargeReadout (block₀)
noncomputable section

def pivot (A:ℚ) (s:ℕ) (f:ℕ→ℚ) (k:ℕ):ℚ:=
  f (s+2*k)-∑j:Fin k,pivot A s f j.val*kernel A (s+2*j.val) (s+2*k)
termination_by k
decreasing_by exact j.isLt

theorem correct (A:ℚ) (s m:ℕ) (f c:ℕ→ℚ)
    (H:∀n,f n=∑j∈range (m+1),c j*kernel A (s+2*j) n):
    ∀k≤m,pivot A s f k=c k:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro K
    rw [pivot,H (s+2*k),Fin.sum_univ_eq_sum_range (fun j=>pivot A s f j*kernel A (s+2*j) (s+2*k))]
    have C:(∑j∈range (m+1),c j*kernel A (s+2*j) (s+2*k))=
      ∑j∈range (k+1),c j*kernel A (s+2*j) (s+2*k):=by
      apply prune _ K
      intro j hj _
      unfold kernel;rw [ite_eq_right (by omega),mul_zero]
    rw [C,sum_range_succ]
    have D:kernel A (s+2*k) (s+2*k)=1:=by simp [kernel,poch]
    rw [D,mul_one]
    have E:(∑j∈range k,pivot A s f j*kernel A (s+2*j) (s+2*k))=
      ∑j∈range k,c j*kernel A (s+2*j) (s+2*k):=by
      apply sum_congr rfl;intro j hj;rw [ih j (mem_range.mp hj) (by have:=mem_range.mp hj;omega)]
    rw [E];ring

def block (p i j d l:ℕ):ℚ:=
  if j-d≤l ∧ l≤j then pivot (base (p:ℚ) i d) (2*(j-d))
    (MellinOddKKFastWardFiniteBand.block p i (2*j) d) (l-(j-d)) else 0

theorem block_exact (p i j d l:ℕ) (hp:1<(p:ℚ)):
    block p i j d l=transfer p i (2*j) d (2*l):=by
  let A:=base (p:ℚ) i d;let s:=j-d
  have S:low (2*j) d=2*s:=by unfold low s;omega
  unfold block transfer MellinOddKKCollinearBandProjection.band
  rw [S]
  by_cases H:s≤l ∧ l≤j
  · rw [ite_eq_left H,ite_eq_left (show 2*s≤2*l ∧ 2*l≤2*j by omega)]
    have E (n:ℕ):MellinOddKKFastWardFiniteBand.block p i (2*j) d n=
        ∑k∈range (min j d+1),weight p i (2*j) d (2*k)*kernel A (2*s+2*k) n:=by
      rw [←MellinOddKKFastWardFiniteBand.exact_block,MellinOddKKIntegerReplay.block_exact,
        physical_even hp]
      apply sum_congr rfl;intro k hk
      rw [show 2*s+2*k=2*(j-d+k) by unfold s;omega]
    change pivot A (2*s) (MellinOddKKFastWardFiniteBand.block p i (2*j) d) (l-s)=_
    rw [correct A (2*s) (min j d) _ (fun k=>weight p i (2*j) d (2*k)) E (l-s) (by unfold s;omega)]
    rw [show 2*l-2*s=2*(l-s) by omega]
  · rw [ite_eq_right H,ite_eq_right (by omega)]

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (MellinOddKKExecutableProjectedRows.projected (MellinOddKKChargeReadout.a₀ p+q)
    (MellinOddKKChargeReadout.source₀ p q) (2*l)-
      MellinOddKKTriangularReplay.addTerms (fun i=>
        MellinOddKKTriangularReplay.addTerms (fun k=>g i (l+k)*block p i (l+k) (q-i) l) (q-i+1)) q)/
    MellinOddKKChargeReadout.head₀ p q (2*l)

theorem same (g:ℕ→ℕ→ℚ) (p q l:ℕ) (hp:1<(p:ℚ)):
    trial g p q l=MellinOddKKExecutableProjectedRows.trial g p q l:=by
  unfold trial MellinOddKKExecutableProjectedRows.trial
  simp only [block_exact _ _ _ _ _ hp,MellinOddKKExecutableProjectedRows.block_exact _ _ _ _ _ hp]

#print axioms block_exact
#print axioms same
end
end AdS4CFT3.MellinOddKKEvenBandPivot
