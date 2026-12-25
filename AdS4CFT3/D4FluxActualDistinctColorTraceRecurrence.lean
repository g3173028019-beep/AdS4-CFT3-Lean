import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Exact finite color assignments and collision recurrence

For any commutative ring, the injective color-assignment sum for
m dressed rows counts each ordered assignment to distinct branes.
Inserting one additional trace either hits an unused brane (the
new injective sum), or it hits the unique already occupied brane
and multiplies its actual row polynomial. This finite identity
is the core of arbitrary rank and mixed-flavor trace generation.
There is no generic-distinct-eigenvalue assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualDistinctColorTraceRecurrence
variable {R:Type*} [CommRing R]
abbrev Letter (N:ℕ):=Fin N→R
abbrev Word (N m:ℕ):=Fin m→Letter (R:=R) N
def trace {N:ℕ} (a:Letter (R:=R) N):R:=∑i:Fin N,a i
def distinct {N m:ℕ} (v:Word (R:=R) N m):R:=
  ∑f:Fin m→Fin N,if Function.Injective f then ∏j:Fin m,v j (f j) else 0
def merge {N m:ℕ} (a:Letter (R:=R) N) (v:Word (R:=R) N m) (j:Fin m):Word (R:=R) N m:=
  fun l c=>if l=j then a c*v l c else v l c
def outside {N m:ℕ} (a:Letter (R:=R) N) (f:Fin m→Fin N):R:=
  ∑c:Fin N,if c∈Set.range f then 0 else a c
def weight {N m:ℕ} (v:Word (R:=R) N m) (f:Fin m→Fin N):R:=
  ∏j:Fin m,v j (f j)
theorem unused_plus_used {N m:ℕ} (a:Letter (R:=R) N) {f:Fin m→Fin N}
    (hf:Function.Injective f):
    trace a=outside a f+∑j:Fin m,a (f j):=by
  classical
  have E:(Finset.univ:Finset (Fin N)).filter (fun c=>c∈Set.range f)=
      (Finset.univ:Finset (Fin m)).image f:=by
    ext c;simp
  have H:(∑c:Fin N,if c∈Set.range f then a c else 0)=∑j:Fin m,a (f j):=by
    rw [←Finset.sum_filter,E,Finset.sum_image]
    exact fun i _ j _ h=>hf h
  unfold trace outside
  rw [←H,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro c _
  by_cases h:c∈Set.range f <;>simp [h]
theorem merge_weight {N m:ℕ} (a:Letter (R:=R) N) (v:Word (R:=R) N m)
    (f:Fin m→Fin N) (j:Fin m):
    weight (merge a v j) f=a (f j)*weight v f:=by
  classical
  unfold weight
  have H(l:Fin m):merge a v j l (f l)=(if l=j then a (f l) else 1)*v l (f l):=by
    by_cases h:l=j <;>simp [merge,h]
  simp_rw [H,Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq'];simp
theorem distinct_cons {N m:ℕ} (a:Letter (R:=R) N) (v:Word (R:=R) N m):
    distinct (Fin.cons a v)=
      ∑f:Fin m→Fin N,if Function.Injective f then outside a f*weight v f else 0:=by
  classical
  let F:Fin N × (Fin m→Fin N)≃(Fin (m+1)→Fin N):=Fin.consEquiv (fun _=>Fin N)
  calc
    _=∑x:Fin N × (Fin m→Fin N),
      if Function.Injective (Fin.cons (α:=fun _=>Fin N) x.1 x.2) then
        ∏j:Fin (m+1),(Fin.cons (α:=fun _=>Letter (R:=R) N) a v) j ((Fin.cons (α:=fun _=>Fin N) x.1 x.2) j) else 0:=by
      exact (Equiv.sum_comp F (fun f=>
        if Function.Injective f then ∏j:Fin (m+1),(Fin.cons (α:=fun _=>Letter (R:=R) N) a v) j (f j) else 0)).symm
    _=∑f:Fin m→Fin N,∑c:Fin N,if Function.Injective (Fin.cons (α:=fun _=>Fin N) c f) then
        ∏j:Fin (m+1),(Fin.cons (α:=fun _=>Letter (R:=R) N) a v) j ((Fin.cons (α:=fun _=>Fin N) c f) j) else 0:=by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl;intro f _
      by_cases h:Function.Injective f
      · rw [if_pos h,outside,Finset.sum_mul]
        apply Finset.sum_congr rfl;intro c _
        by_cases E:c∈Set.range f
        · simp [Fin.cons_injective_iff,h,E]
        · simp [Fin.cons_injective_iff,h,E,Fin.prod_univ_succ,weight]
      · simp [Fin.cons_injective_iff,h]
theorem merged_sum {N m:ℕ} (a:Letter (R:=R) N) (v:Word (R:=R) N m):
    (∑j:Fin m,distinct (merge a v j))=
      ∑f:Fin m→Fin N,if Function.Injective f then
        (∑j:Fin m,a (f j))*weight v f else 0:=by
  classical
  unfold distinct
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro f _
  by_cases h:Function.Injective f
  · simp only [if_pos h]
    change (∑j:Fin m,weight (merge a v j) f)=_
    simp_rw [merge_weight]
    rw [Finset.sum_mul]
  · simp [h]
theorem exact_collision_recurrence {N m:ℕ} (a:Letter (R:=R) N) (v:Word (R:=R) N m):
    trace a*distinct v=distinct (Fin.cons a v)+∑j:Fin m,distinct (merge a v j):=by
  classical
  rw [distinct_cons,merged_sum,distinct,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro f _
  by_cases H:Function.Injective f
  · simp only [if_pos H]
    rw [unused_plus_used a H,add_mul]
    rfl
  · simp [H]
theorem empty_word {N:ℕ} (v:Word (R:=R) N 0):distinct v=1:=by
  classical
  let f:Fin 0→Fin N:=Fin.elim0
  have E:∀g:Fin 0→Fin N,g=f:=fun g=>funext (fun i=>Fin.elim0 i)
  rw [distinct,Finset.sum_eq_single f]
  · have H:Function.Injective f:=fun i=>Fin.elim0 i
    simp [H]
  · intro g _ h;exact (h (E g)).elim
  · intro h;exact (h (Finset.mem_univ _)).elim
theorem over_rank_zero {N m:ℕ} (h:N<m) (v:Word (R:=R) N m):distinct v=0:=by
  classical
  unfold distinct
  apply Finset.sum_eq_zero;intro f _
  rw [if_neg]
  intro F
  have M:=Fintype.card_le_of_injective f F
  simp at M;omega
end D4FluxActualDistinctColorTraceRecurrence
#print axioms AdS4CFT3.D4FluxActualDistinctColorTraceRecurrence.exact_collision_recurrence
#print axioms AdS4CFT3.D4FluxActualDistinctColorTraceRecurrence.over_rank_zero
