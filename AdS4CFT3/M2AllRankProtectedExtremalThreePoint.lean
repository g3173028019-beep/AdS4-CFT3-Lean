import AdS4CFT3.M2AllRankProtectedTraceLocalizedGram
/-!
# The actual localized extremal protected three-point product

Two independently placed highest-weight null insertions have no
mutual contractions. Their combined matrix trace cycle is the
direct sum of the two trace permutations, and every permitted
edge to the opposite null insertion has exactly the old ordered
covariance. This proves equality of the genuine three-station
charged Wick observable and the previously measured two-station
Gram of the combined left product, without assuming a classical
angular norm, suppressing color contractions or replacing the
localized weight by a diagonal oscillator model.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset Complex M2AllRankOrdered M2FIRankTwo.Ordered
variable {N m n:ℕ}

def blockEquiv (m n:ℕ):Fin m⊕Fin n≃Fin (m+n):=finSumFinEquiv

def blockTrace (s:TraceType m) (t:TraceType n):TraceType (m+n):=
  (blockEquiv m n).permCongr (Equiv.sumCongr s t)

def leftGroup (m n:ℕ) (i:Fin (m+n)):Fin 3:=
  match (blockEquiv m n).symm i with
  | Sum.inl _=>0
  | Sum.inr _=>1

def threeSiteTag (m n:ℕ):NullSlots (m+n)→Fin 3
  | Sum.inl i=>leftGroup m n i
  | Sum.inr _=>2

def collapseSite (i:Fin 3):Fin 2:=if i=2 then 1 else 0

lemma left_group_block (s:TraceType m) (t:TraceType n) (i:Fin (m+n)):
    leftGroup m n (blockTrace s t i)=leftGroup m n i:=by
  obtain ⟨j,rfl⟩:∃j,blockEquiv m n j=i:=⟨(blockEquiv m n).symm i,by simp⟩
  cases j <;> simp [leftGroup,blockTrace]

lemma three_site_collapses (i:NullSlots (m+n)):
    collapseSite (threeSiteTag m n i)=nullSite i:=by
  cases i with
  | inl i=>
    change collapseSite (leftGroup m n i)=0
    unfold leftGroup
    split <;>norm_num [collapseSite]
  | inr i=>norm_num [collapseSite,threeSiteTag,nullSite]

def extremalThreeNetwork (s:TraceType m) (t:TraceType n) (r:TraceType (m+n)):
    TraceNetwork 3 ((m+n)+(m+n)):=
  ⟨threeSiteTag m n ∘ (slotsEquiv (m+n)).symm,
    (nullTraceNetwork (blockTrace s t) r).loop,by
    intro i
    obtain ⟨j,rfl⟩:∃j,slotsEquiv (m+n) j=i:=
      ⟨(slotsEquiv (m+n)).symm i,by simp⟩
    cases j with
    | inl j=>simpa [nullTraceNetwork,nullPerm,threeSiteTag] using left_group_block s t j
    | inr j=>simp [nullTraceNetwork,nullPerm,threeSiteTag]⟩

def threeNullPolarizations:Fin 3→Spinor:=nullPolarizations ∘ collapseSite

lemma three_kernel_collapses (x:Fin N→ℝ) (i j:Fin 3) (a b:Fin N):
    kernel x threeNullPolarizations i j a b=
      kernel x nullPolarizations (collapseSite i) (collapseSite j) a b:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel,threeNullPolarizations,collapseSite,nullPolarizations,flavor]

theorem actual_three_site_wick (x:Fin N→ℝ) (s:TraceType m) (t:TraceType n)
    (r:TraceType (m+n)):
    fullOrdered x (extremalThreeNetwork s t r) threeNullPolarizations=
      fullOrdered x (nullTraceNetwork (blockTrace s t) r) nullPolarizations:=by
  unfold fullOrdered
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  have H:validColors (extremalThreeNetwork s t r) q u↔
      validColors (nullTraceNetwork (blockTrace s t) r) q u:=Iff.rfl
  rw [propext H]
  split_ifs
  · unfold topologicalGraph
    apply prod_congr rfl
    intro i _
    rw [three_kernel_collapses]
    simp only [extremalThreeNetwork,nullTraceNetwork,Function.comp_apply,three_site_collapses]
  · rfl

def actualProtectedTriple (s:TraceType m) (t:TraceType n) (r:TraceType (m+n))
    (φ:Fin 3→ℝ):ℂ:=
  normalized 0 (fun x:Fin N→ℝ=>fullCharged x φ
    (extremalThreeNetwork s t r) threeNullPolarizations)

theorem actual_extremal_three_point (s:TraceType m) (t:TraceType n) (r:TraceType (m+n))
    (φ:Fin 3→ℝ):
    actualProtectedTriple (N:=N) s t r φ=actualProtectedPair (N:=N) (blockTrace s t) r:=by
  unfold actualProtectedTriple actualProtectedPair
  simp_rw [all_closed_transport_drops,actual_three_site_wick]

end AdS4CFT3.M2AllRankTraceGram
