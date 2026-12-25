import AdS4CFT3.D4FluxActualMultiflavorDistinctTraces
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Universal mixed trace collision relations at arbitrary physical rank

Use an independent polynomial variable for every positive allowed
row monomial, with no trace relation assumed. The universal distinct
word is recursively defined by the already proved exact collision
recurrence. Its actual trace image is the injective color sum.
Consequently every length-(N+1) universal distinct word belongs
to the genuine relation ideal. Its leading term is the product
of all N+1 trace letters with unit coefficient; the remainder has
strictly fewer trace factors. This is the universal fundamental
finite-rank collision identity, not merely a numerical determinant
check. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualUniversalTraceCollisionRelations
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (Row weight trace)
open D4FluxActualVeroneseBraneLetters (weight_add)
open D4FluxActualMultiflavorDistinctTraces (distinctRows mergedRows actual_recurrence distinct_empty rowWord)
open D4FluxActualDistinctColorTraceRecurrence (over_rank_zero)
abbrev Letter (k:ℕ):={r:Row//k∣weight r ∧ 0<weight r}
abbrev Formal (k:ℕ):=MvPolynomial (Letter k) ℂ
def plus {k:ℕ} (r s:Letter k):Letter k:=⟨r.val+s.val,by
  rw [weight_add];exact dvd_add r.property.1 s.property.1,by rw [weight_add];omega⟩
def merged {k m:ℕ} (r:Letter k) (v:Fin m→Letter k) (j:Fin m):Fin m→Letter k:=
  fun i=>if i=j then plus r (v i) else v i
theorem merged_val {k m:ℕ} (r:Letter k) (v:Fin m→Letter k) (j:Fin m):
    (fun i=>(merged r v j i).val)=mergedRows r.val (fun i=>(v i).val) j:=by
  funext i
  by_cases E:i=j <;>simp [merged,mergedRows,E,plus]
def distinctFormal {k:ℕ} : (m:ℕ)→(Fin m→Letter k)→Formal k
  | 0,_=>1
  | m+1,v=>X (v 0)*distinctFormal m (fun i=>v i.succ)-
      ∑j:Fin m,distinctFormal m (merged (v 0) (fun i=>v i.succ) j)
def topWord {k m:ℕ} (v:Fin m→Letter k):Formal k:=∏i:Fin m,X (v i)
def traceMap (N k:ℕ):Formal k→ₐ[ℂ]Polys N:=aeval (fun r:Letter k=>trace r.val)
theorem actual_image (N k m:ℕ) (v:Fin m→Letter k):
    traceMap N k (distinctFormal m v)=distinctRows (fun i=>(v i).val):=by
  induction m with
  | zero=>rw [distinctFormal,map_one,distinct_empty]
  | succ m IH=>
    let r:=v 0
    let t:Fin m→Letter k:=fun i=>v i.succ
    have V:(fun i=>(v i).val)=Fin.cons r.val (fun i=>(t i).val):=by
      funext i;cases i using Fin.cases <;>rfl
    simp only [distinctFormal,map_sub,map_mul,map_sum]
    rw [show traceMap N k (X (v 0))=trace (v 0).val from aeval_X _ _]
    simp_rw [IH,merged_val]
    rw [V]
    rw [sub_eq_iff_eq_add]
    exact actual_recurrence r.val (fun i=>(t i).val)
theorem relation_ideal_member (N k:ℕ) (v:Fin (N+1)→Letter k):
    distinctFormal (N+1) v∈RingHom.ker (traceMap N k).toRingHom:=by
  rw [RingHom.mem_ker]
  change traceMap N k (distinctFormal (N+1) v)=0
  rw [actual_image]
  exact over_rank_zero (by omega) (rowWord (fun i=>(v i).val))
theorem degree_bound (k m:ℕ) (v:Fin m→Letter k):
    (distinctFormal m v).totalDegree≤m:=by
  induction m with
  | zero=>simp [distinctFormal]
  | succ m IH=>
    rw [distinctFormal]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have T:=IH (fun i=>v i.succ)
      omega
    · apply totalDegree_finsetSum_le
      intro j _
      exact (IH _).trans (by omega)
theorem leading_remainder (k m:ℕ) (v:Fin (m+1)→Letter k):
    (distinctFormal (m+1) v-topWord v).totalDegree≤m:=by
  induction m with
  | zero=>
    simp [distinctFormal,topWord]
  | succ m IH=>
    let r:=v 0
    let t:Fin (m+1)→Letter k:=fun i=>v i.succ
    have E:distinctFormal (m+2) v-topWord v=
        X r*(distinctFormal (m+1) t-topWord t)-
          ∑j:Fin (m+1),distinctFormal (m+1) (merged r t j):=by
      simp only [distinctFormal,topWord,Fin.prod_univ_succ,r,t]
      ring
    rw [E]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have T:=IH t
      omega
    · apply totalDegree_finsetSum_le
      intro j _
      exact degree_bound k (m+1) (merged r t j)
def collisionIdeal (N k:ℕ):Ideal (Formal k):=
  Ideal.span (Set.range (fun v:Fin (N+1)→Letter k=>distinctFormal (N+1) v))
theorem collisionIdeal_le_kernel (N k:ℕ):
    collisionIdeal N k≤RingHom.ker (traceMap N k).toRingHom:=by
  rw [collisionIdeal,Ideal.span_le]
  rintro f ⟨v,rfl⟩
  exact relation_ideal_member N k v
theorem topword_reduction (N k:ℕ) (v:Fin (N+1)→Letter k):
    ∃g:Formal k,g.totalDegree≤N ∧ topWord v-g∈collisionIdeal N k:=by
  refine ⟨topWord v-distinctFormal (N+1) v,?_,?_⟩
  · rw [←neg_sub,totalDegree_neg]
    exact leading_remainder k N v
  · rw [sub_sub_cancel]
    exact Ideal.subset_span ⟨v,rfl⟩
end AdS4CFT3.D4FluxActualUniversalTraceCollisionRelations
#print axioms AdS4CFT3.D4FluxActualUniversalTraceCollisionRelations.topword_reduction
