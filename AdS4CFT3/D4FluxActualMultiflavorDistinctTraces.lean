import AdS4CFT3.D4FluxActualVeroneseBraneLetters
import AdS4CFT3.D4FluxActualDistinctColorTraceRecurrence

/-! # Actual mixed row trace products and distinct-brane sums

For any ordered sequence of allowed mixed four-flavor exponent rows,
their injective color-assignment sum is an actual polynomial in the
single-row traces. We keep exact total row weight and its bound
through collision merges. Hence a symmetric product sector whose row
weights sum to less than B can be synthesized using only trace
generators of row weight less than B. This is the finite-rank
monopole dressing algebra on Cartesian eigenvalues, not a statement
about local interacting quantum disorder OPE coefficients. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualMultiflavorDistinctTraces
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row weight rowMonomial trace physicalRing trace_physical)
open D4FluxActualVeroneseBraneLetters (weight_add rowMonomial_add rowMonomial_zero)
open D4FluxActualDistinctColorTraceRecurrence (distinct merge exact_collision_recurrence empty_word)
def rowWord {N m:ℕ} (v:Fin m→Row):D4FluxActualDistinctColorTraceRecurrence.Word (R:=Polys N) N m:=
  fun j i=>rowMonomial i (v j)
def distinctRows {N m:ℕ} (v:Fin m→Row):Polys N:=distinct (rowWord v)
def mergedRows {m:ℕ} (r:Row) (v:Fin m→Row) (j:Fin m):Fin m→Row:=
  fun l=>if l=j then r+v l else v l
theorem merged_actual {N m:ℕ} (r:Row) (v:Fin m→Row) (j:Fin m):
    merge (fun i:Fin N=>rowMonomial i r) (rowWord v) j=rowWord (mergedRows r v j):=by
  funext l i
  by_cases h:l=j <;> simp [merge,rowWord,mergedRows,h,rowMonomial_add]
theorem cons_actual {N m:ℕ} (r:Row) (v:Fin m→Row):
    rowWord (N:=N) (Fin.cons r v)=Fin.cons (fun i=>rowMonomial i r) (rowWord v):=by
  funext j i;cases j using Fin.cases <;>rfl
theorem actual_recurrence {N m:ℕ} (r:Row) (v:Fin m→Row):
    trace (N:=N) r*distinctRows v=
      distinctRows (Fin.cons r v)+∑j:Fin m,distinctRows (mergedRows r v j):=by
  have E:=exact_collision_recurrence (fun i:Fin N=>rowMonomial i r) (rowWord v)
  simp_rw [merged_actual] at E
  rwa [←cons_actual] at E
theorem distinct_empty {N:ℕ} (v:Fin 0→Row):distinctRows (N:=N) v=1:=empty_word _
def totalRow {m:ℕ} (v:Fin m→Row):Row:=∑j:Fin m,v j
theorem total_weight {m:ℕ} (v:Fin m→Row):
    weight (totalRow v)=∑j:Fin m,weight (v j):=by
  simp only [weight,totalRow,Finset.sum_apply]
  exact Finset.sum_comm
theorem merged_total {m:ℕ} (r:Row) (v:Fin m→Row) (j:Fin m):
    totalRow (mergedRows r v j)=r+totalRow v:=by
  classical
  have E(l:Fin m):mergedRows r v j l=(if l=j then r else 0)+v l:=by
    by_cases h:l=j <;>simp [mergedRows,h]
  unfold totalRow
  simp_rw [E,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq'];simp
theorem cons_total {m:ℕ} (r:Row) (v:Fin m→Row):
    totalRow (Fin.cons r v)=r+totalRow v:=by simp [totalRow,Fin.sum_univ_succ]
theorem total_allowed {m k:ℕ} (v:Fin m→Row) (h:∀j,k∣weight (v j)):
    k∣weight (totalRow v):=by
  rw [total_weight]
  apply Finset.dvd_sum;intro j _;exact h j
theorem merged_allowed {m k:ℕ} {r:Row} {v:Fin m→Row} (hr:k∣weight r)
    (hv:∀j,k∣weight (v j)) (j l:Fin m):k∣weight (mergedRows r v j l):=by
  by_cases H:l=j
  · simp only [mergedRows,H,if_true,weight_add]
    exact dvd_add hr (hv j)
  · simp [mergedRows,H,hv l]
theorem merged_positive {m:ℕ} {r:Row} {v:Fin m→Row} (hr:0<weight r)
    (hv:∀j,0<weight (v j)) (j l:Fin m):0<weight (mergedRows r v j l):=by
  by_cases H:l=j
  · simp only [mergedRows,H,if_true,weight_add]
    omega
  · simp [mergedRows,H,hv l]
def traceBound (N k B:ℕ):Subalgebra ℂ (Polys N):=
  Algebra.adjoin ℂ {p | ∃r:Row,k∣weight r ∧ weight r≤B ∧ p=trace r}
theorem generator_mem {N k B:ℕ} {r:Row} (h:k∣weight r) (H:weight r≤B):
    trace (N:=N) r∈traceBound N k B:=
  Algebra.subset_adjoin ⟨r,h,H,rfl⟩
theorem distinct_mem_traceBound {N k B m:ℕ} (v:Fin m→Row)
    (h:∀j,k∣weight (v j)) (H:weight (totalRow v)≤B):
    distinctRows (N:=N) v∈traceBound N k B:=by
  classical
  induction m with
  | zero=>rw [distinct_empty];exact Subalgebra.one_mem _
  | succ m IH=>
    let r:=v 0
    let tail:Fin m→Row:=fun j=>v j.succ
    have E:Fin.cons r tail=v:=by funext i;cases i using Fin.cases <;>rfl
    have H0:k∣weight r:=h 0
    have HT:∀j,k∣weight (tail j):=fun j=>h j.succ
    have B0:weight r+weight (totalRow tail)≤B:=by
      rw [←E,cons_total,weight_add] at H;exact H
    have M:=actual_recurrence (N:=N) r tail
    rw [E] at M
    have Q:trace r*distinctRows tail∈traceBound N k B:=
      (traceBound N k B).mul_mem (generator_mem H0 (by omega)) (IH tail HT (by omega))
    have Z:∑j:Fin m,distinctRows (N:=N) (mergedRows r tail j)∈traceBound N k B:=by
      apply (traceBound N k B).sum_mem;intro j _
      apply IH _ (merged_allowed H0 HT j)
      rw [merged_total,weight_add];exact B0
    have T:= (traceBound N k B).sub_mem Q Z
    rw [M,add_sub_cancel_right] at T
    exact T
theorem traceBound_le_physical (N k B:ℕ):traceBound N k B≤physicalRing N k:=by
  apply Algebra.adjoin_le
  rintro p ⟨r,h,_,rfl⟩;exact trace_physical r h
end AdS4CFT3.D4FluxActualMultiflavorDistinctTraces
#print axioms AdS4CFT3.D4FluxActualMultiflavorDistinctTraces.distinct_mem_traceBound
