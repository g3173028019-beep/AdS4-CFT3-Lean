import AdS4CFT3.M2AllRankProtectedExtremalThreePoint
/-!
# Symmetric color-edge tensor of a genuine trace-block product

The independent colorings of the two left highest-weight
insertions are exactly all colorings of their combined trace
permutation. The combined product's symmetrization is controlled
by the complete two-block subgroup, including multiplicities
of repeated edges. This is the finite-rank identity required
to descend the actual physical product to the Gram radical.
-/
noncomputable section
open scoped Classical
open Finset Complex
namespace AdS4CFT3.M2AllRankTraceGram
variable {N m n:ℕ} {α:Type*}

def mergeWord (u:Fin m→α) (v:Fin n→α):Fin (m+n)→α:=
  Sum.elim u v ∘ (blockEquiv m n).symm

def firstWord (w:Fin (m+n)→α):Fin m→α:=
  fun i=>w (blockEquiv m n (Sum.inl i))

def secondWord (w:Fin (m+n)→α):Fin n→α:=
  fun i=>w (blockEquiv m n (Sum.inr i))

@[simp] lemma merge_word_first (u:Fin m→α) (v:Fin n→α):
    firstWord (mergeWord u v)=u:=by
  funext i
  simp [firstWord,mergeWord]

@[simp] lemma merge_word_second (u:Fin m→α) (v:Fin n→α):
    secondWord (mergeWord u v)=v:=by
  funext j
  simp [secondWord,mergeWord]

@[simp] lemma merge_word_parts (w:Fin (m+n)→α):
    mergeWord (firstWord w) (secondWord w)=w:=by
  funext i
  obtain ⟨j,rfl⟩:∃j,blockEquiv m n j=i:=⟨(blockEquiv m n).symm i,by simp⟩
  cases j <;> simp [mergeWord,firstWord,secondWord]

def wordBlockEquiv (α:Type*) (m n:ℕ):(Fin m→α)×(Fin n→α)≃(Fin (m+n)→α):=
  ⟨fun p=>mergeWord p.1 p.2,
    fun w=>(firstWord w,secondWord w),
    fun p=>by simp,
    merge_word_parts⟩

lemma merge_word_perm (u:Fin m→α) (v:Fin n→α) (p:TraceType m) (q:TraceType n):
    mergeWord (u ∘ p) (v ∘ q)=mergeWord u v ∘ blockTrace p q:=by
  funext i
  obtain ⟨j,rfl⟩:∃j,blockEquiv m n j=i:=⟨(blockEquiv m n).symm i,by simp⟩
  cases j <;> simp [mergeWord,blockTrace]

lemma edge_word_block (s:TraceType m) (t:TraceType n) (u:Coloring N m) (v:Coloring N n):
    edgeWord (blockTrace s t) (mergeWord u v)=mergeWord (edgeWord s u) (edgeWord t v):=by
  funext i
  obtain ⟨j,rfl⟩:∃j,blockEquiv m n j=i:=⟨(blockEquiv m n).symm i,by simp⟩
  cases j <;> simp [edgeWord,mergeWord,blockTrace]

lemma eq_merge_word_iff (u:Fin m→α) (v:Fin n→α) (w:Fin (m+n)→α):
    mergeWord u v=w↔u=firstWord w∧v=secondWord w:=by
  constructor
  · intro E
    constructor
    · simpa using (congrArg firstWord E)
    · simpa using (congrArg secondWord E)
  · rintro ⟨E,F⟩
    rw [E,F,merge_word_parts]

lemma sym_count_symm {d:ℕ} (u v:EdgeWord N d):symCount u v=symCount v u := by
  unfold symCount
  let I:TraceType d≃TraceType d:=Equiv.inv _
  rw [←Equiv.sum_comp I]
  apply sum_congr rfl
  intro p _
  have H:(u ∘ (I p)=v)↔v ∘ p=u:=by
    constructor
    · intro E
      funext i
      have J:=congrFun E (p i)
      change u (p.symm (p i))=v (p i) at J
      change v (p i)=u i
      simpa only [p.symm_apply_apply] using J.symm
    · intro E
      funext i
      have J:=congrFun E (p.symm i)
      change v (p (p.symm i))=u (p.symm i) at J
      change u (p.symm i)=v i
      simpa only [p.apply_symm_apply] using J.symm
  simp only [H]

lemma sym_count_left_perm {d:ℕ} (u v:EdgeWord N d) (p:TraceType d):
    symCount (u ∘ p) v=symCount u v:=by
  rw [sym_count_symm (u ∘ p) v,symCount_perm,sym_count_symm v u]

lemma sym_count_two_block_sum (u:EdgeWord N m) (v:EdgeWord N n)
    (w:EdgeWord N (m+n)):
    (∑p:TraceType (m+n),
      symCount u (firstWord (w ∘ p))*symCount v (secondWord (w ∘ p)))=
      ((m.factorial:ℝ)*(n.factorial:ℝ))*symCount (mergeWord u v) w:=by
  have E(p:TraceType (m+n)):
      symCount u (firstWord (w ∘ p))*symCount v (secondWord (w ∘ p))=
      ∑q:TraceType m,∑r:TraceType n,
        if mergeWord (u ∘ q) (v ∘ r)=w ∘ p then 1 else 0:=by
    unfold symCount
    rw [sum_mul]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    have H:=eq_merge_word_iff (u ∘ q) (v ∘ r) (w ∘ p)
    by_cases Q:u ∘ q=firstWord (w ∘ p)
    · by_cases R:v ∘ r=secondWord (w ∘ p)
      · rw [if_pos Q,if_pos R,if_pos (H.mpr ⟨Q,R⟩),mul_one]
      · rw [if_pos Q,if_neg R,if_neg (fun Z=>R (H.mp Z).2),mul_zero]
    · rw [if_neg Q,if_neg (fun Z=>Q (H.mp Z).1),zero_mul]
  simp_rw [E]
  rw [sum_comm]
  have J(q:TraceType m):
      (∑p:TraceType (m+n),∑r:TraceType n,
        if mergeWord (u ∘ q) (v ∘ r)=w ∘ p then (1:ℝ) else 0)=
      (n.factorial:ℝ)*symCount (mergeWord u v) w:=by
    rw [sum_comm]
    have H(r:TraceType n):
        (∑p:TraceType (m+n),
          if mergeWord (u ∘ q) (v ∘ r)=w ∘ p then (1:ℝ) else 0)=
        symCount (mergeWord u v) w:=by
      calc
        _=symCount w (mergeWord (u ∘ q) (v ∘ r)):=by
          unfold symCount
          apply sum_congr rfl
          intro p _
          by_cases B:mergeWord (u ∘ q) (v ∘ r)=w ∘ p
          · rw [if_pos B,if_pos B.symm]
          · rw [if_neg B,if_neg (Ne.symm B)]
        _=symCount (mergeWord (u ∘ q) (v ∘ r)) w:=sym_count_symm _ _
        _=symCount (mergeWord u v) w:=by
          rw [merge_word_perm,sym_count_left_perm]
    simp_rw [H]
    simp [Fintype.card_perm]
  simp_rw [J]
  simp [Fintype.card_perm,mul_assoc]

theorem block_trace_feature (s:TraceType m) (t:TraceType n) (w:EdgeWord N (m+n)):
    (m.factorial:ℝ)*(n.factorial:ℝ)*traceFeature (blockTrace s t) w=
      ∑p:TraceType (m+n),
        traceFeature s (firstWord (w ∘ p))*traceFeature t (secondWord (w ∘ p)):=by
  symm
  have H(p:TraceType (m+n)):
      traceFeature s (firstWord (w ∘ p))*traceFeature t (secondWord (w ∘ p))=
      ∑u:Coloring N m,∑v:Coloring N n,
        symCount (edgeWord s u) (firstWord (w ∘ p))*
          symCount (edgeWord t v) (secondWord (w ∘ p)):=by
    unfold traceFeature
    simp_rw [sum_mul,mul_sum]
  simp_rw [H]
  rw [sum_comm]
  have E(u:Coloring N m):
      (∑p:TraceType (m+n),∑v:Coloring N n,
        symCount (edgeWord s u) (firstWord (w ∘ p))*
          symCount (edgeWord t v) (secondWord (w ∘ p)))=
      ∑v:Coloring N n,
        (m.factorial:ℝ)*(n.factorial:ℝ)*
          symCount (mergeWord (edgeWord s u) (edgeWord t v)) w:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    exact sym_count_two_block_sum _ _ _
  simp_rw [E,←edge_word_block,←mul_sum]
  unfold traceFeature
  rw [←Equiv.sum_comp (wordBlockEquiv (Fin N) m n),Fintype.sum_prod_type]
  rfl

end AdS4CFT3.M2AllRankTraceGram
