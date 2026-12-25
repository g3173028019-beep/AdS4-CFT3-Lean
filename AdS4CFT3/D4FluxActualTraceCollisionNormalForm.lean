import AdS4CFT3.D4FluxActualUniversalTraceCollisionRelations
import Mathlib.Data.Finsupp.Multiset

/-! # Uniform relation reduction to at most N trace factors

Every universal mixed-trace polynomial, with arbitrarily high
trace number, reduces modulo the actual length-(N+1) collision
relations to a polynomial of trace number at most N. The reduction
is carried out in the genuine trace-symbol polynomial algebra:
represent each monomial by a repeated row word, append one symbol,
and when the trace count reaches N+1 use the unit-leading relation.
Thus higher collision relations or arbitrary additional finite-rank
constraints are not required for spanning the quotient. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTraceCollisionNormalForm
open MvPolynomial
open D4FluxActualUniversalTraceCollisionRelations (Letter Formal topWord collisionIdeal topword_reduction)
variable {k:ℕ}
def word {m:ℕ} (v:Fin m→Letter k):MvPolynomial (Letter k) ℂ:=topWord v
theorem degree_word_le {m:ℕ} (v:Fin m→Letter k):(word v).totalDegree≤m:=by
  apply (totalDegree_finsetProd _ _).trans
  simp
theorem monomial_word (d:Letter k→₀ℕ):
    ∃v:Fin (d.sum (fun _ n=>n))→Letter k,word v=monomial d 1:=by
  classical
  let l:=d.toMultiset.toList
  have L:l.length=d.sum (fun _ n=>n):=by
    rw [Multiset.length_toList,Finsupp.card_toMultiset];rfl
  let v:Fin (d.sum (fun _ n=>n))→Letter k:=fun i=>l.get (Fin.cast L.symm i)
  have V:List.ofFn v=l:=by
    apply List.ext_get
    · simpa using L.symm
    · intro i h₁ h₂;simp [v]
  refine ⟨v,?_⟩
  rw [word,topWord,←List.prod_ofFn]
  change (List.ofFn ((fun r:Letter k=>X r:Letter k→Formal k)∘v)).prod=_
  rw [←List.map_ofFn,V,monomial_eq,C_1,one_mul]
  calc
    _=((d.toMultiset.map (fun r=>X r:Letter k→Formal k)).prod):=by
      rw [←Multiset.coe_toList d.toMultiset,Multiset.map_coe,Multiset.prod_coe]
    _=_:=by
      rw [Finsupp.toMultiset_map,Finsupp.prod_toMultiset,Finsupp.prod_mapDomain_index]
      · intro;exact pow_zero _
      · intro b m n;exact pow_add _ _ _
theorem word_reduction (N:ℕ) {m:ℕ} (v:Fin m→Letter k) (H:m≤N+1):
    ∃g:Formal k,g.totalDegree≤N ∧ word v-g∈collisionIdeal N k:=by
  by_cases E:m≤N
  · exact ⟨word v,(degree_word_le v).trans E,by simp⟩
  · have M:m=N+1:=by omega
    subst m
    exact topword_reduction N k v
theorem monomial_mul_X_reduction (N:ℕ) (d:Letter k→₀ℕ) (c:ℂ) (r:Letter k)
    (H:d.sum (fun _ n=>n)≤N):
    ∃g:Formal k,g.totalDegree≤N ∧ monomial d c*X r-g∈collisionIdeal N k:=by
  obtain ⟨v,E⟩:=monomial_word d
  obtain ⟨h,hg,hi⟩:=word_reduction N (Fin.cons r v) (by omega)
  refine ⟨C c*h,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    simpa using hg
  · have W:word (Fin.cons r v)=X r*monomial d (1:ℂ):=by
      change (∏i:Fin (d.sum (fun _ n=>n)+1),X ((Fin.cons r v) i))=_
      rw [Fin.prod_univ_succ]
      change X r*word v=_
      rw [E]
    rw [W] at hi
    have Z:monomial d c*X r-C c*h=C c*(X r*monomial d 1-h):=by
      rw [mul_sub]
      congr 1
      rw [mul_left_comm, C_mul_monomial,mul_one,mul_comm]
    rw [Z]
    exact (collisionIdeal N k).mul_mem_left _ hi
theorem polynomial_mul_X_reduction (N:ℕ) (F:Formal k) (hF:F.totalDegree≤N) (r:Letter k):
    ∃G:Formal k,G.totalDegree≤N ∧ F*X r-G∈collisionIdeal N k:=by
  classical
  have E (d:Letter k→₀ℕ):
      ∃g:Formal k,d∈F.support→g.totalDegree≤N ∧
        monomial d (F.coeff d)*X r-g∈collisionIdeal N k:=by
    by_cases hd:d∈F.support
    · obtain ⟨g,H,I⟩:=monomial_mul_X_reduction N d (F.coeff d) r ((le_totalDegree hd).trans hF)
      exact ⟨g,fun _=>⟨H,I⟩⟩
    · exact ⟨0,fun h=>(hd h).elim⟩
  choose g hg using E
  refine ⟨∑d∈F.support,g d,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro d hd;exact (hg d hd).1
  · have H:(∑d∈F.support,(monomial d (F.coeff d)*X r-g d))∈collisionIdeal N k:=by
      apply (collisionIdeal N k).sum_mem
      intro d hd;exact (hg d hd).2
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,F.support_sum_monomial_coeff] at H
    exact H
theorem actual_normal_form (N k:ℕ) (F:Formal k):
    ∃G:Formal k,G.totalDegree≤N ∧ F-G∈collisionIdeal N k:=by
  induction F using MvPolynomial.induction_on with
  | C a=>exact ⟨C a,by simp,by simp⟩
  | add F G hf hg=>
    obtain ⟨F',hfD,hfI⟩:=hf
    obtain ⟨G',hgD,hgI⟩:=hg
    refine ⟨F'+G',(totalDegree_add _ _).trans (max_le hfD hgD),?_⟩
    rw [show F+G-(F'+G')=(F-F')+(G-G') by ring]
    exact (collisionIdeal N k).add_mem hfI hgI
  | mul_X F r hf=>
    obtain ⟨G,hgD,hgI⟩:=hf
    obtain ⟨H,hHD,hHI⟩:=polynomial_mul_X_reduction N G hgD r
    refine ⟨H,hHD,?_⟩
    have Z:((F-G)*X r)∈collisionIdeal N k:=by
      rw [mul_comm]
      exact (collisionIdeal N k).mul_mem_left _ hgI
    rw [show F*X r-H=(F-G)*X r+(G*X r-H) by ring]
    exact (collisionIdeal N k).add_mem Z hHI
end AdS4CFT3.D4FluxActualTraceCollisionNormalForm
#print axioms AdS4CFT3.D4FluxActualTraceCollisionNormalForm.actual_normal_form
