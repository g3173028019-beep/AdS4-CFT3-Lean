import AdS4CFT3.D4FluxActualBargmannGramLinearity
import AdS4CFT3.D4FluxActualTraceAssignmentLeadingRows

/-! # Exact actual Gaussian overlaps of arbitrary mixed trace words

Expand every realized trace product by its genuine assignments
of positive mixed row letters to color indices. Two terms have
nonzero Gaussian overlap exactly when all four flavor exponents
agree on every actual color; their contraction is the product
of coordinate occupation factorials. This is a finite all-word
matrix formula on the actual Cartesian polynomial algebra.
In particular a single output trace can pair with a product of
arbitrary input traces only when all input letters hit the same
physical brane and their mixed row exponents sum to the output.
No planar factorization or interacting SCFT OPE is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceWordContractions
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row row weight rowExponent rowExponent_entry rowMonomial trace)
open D4FluxActualUniversalTraceCollisionRelations (Letter traceMap topWord)
open D4FluxActualTraceCollisionNormalForm (word)
open D4FluxActualTraceAssignmentLeadingRows (assignmentExponent trace_word_expansion occupied occupied_iff)
open D4FluxActualCartesianBargmannMonomials (factorialNorm)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannGramLinearity (gram_sum_left gram_sum_right gram_monomial_one)
variable {N k m n:ℕ}
def rowFact (r:Row):ℕ:=∏a:Fin 4,(r a).factorial
theorem rowFact_pos (r:Row):0<rowFact r:=Finset.prod_pos (fun _ _=>Nat.factorial_pos _)
theorem row_factorial (i:Fin N) (r:Row):factorialNorm (rowExponent i r)=rowFact r:=by
  classical
  rw [factorialNorm,Fintype.prod_prod_type,Finset.prod_eq_single i]
  · simp [rowExponent_entry,rowFact]
  · intro j _ H
    simp [rowExponent_entry,Ne.symm H]
  · simp
theorem row_at (i j:Fin N) (r:Row):row (rowExponent i r) j=if i=j then r else 0:=by
  funext a
  by_cases H:i=j <;>simp [row,rowExponent_entry,H]
theorem row_occupied (i:Fin N) (r:Letter k):occupied (rowExponent i r.val)={i}:=by
  ext j
  simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,row_at]
  by_cases H:i=j
  · subst j
    simp [r.property.2]
  · simp [H,Ne.symm H,weight]
def totalRows (v:Fin m→Letter k):Row:=∑j:Fin m,(v j).val
theorem assignment_constant (i:Fin N) (v:Fin m→Letter k):
    assignmentExponent v (fun _=>i)=rowExponent i (totalRows v):=by
  classical
  ext ja
  rcases ja with ⟨j,a⟩
  simp only [assignmentExponent,Finset.sum_apply',rowExponent_entry,totalRows,Finset.sum_apply]
  by_cases H:i=j <;>simp [H]
theorem rowExponent_injective (i:Fin N):Function.Injective (rowExponent i):=by
  intro r s E
  funext a
  have H:=congrArg (fun d:ActualExponent N=>d (i,a)) E
  simpa [rowExponent_entry] using H
theorem exact_single_output_match (i:Fin N) (r:Letter k) (v:Fin m→Letter k) (f:Fin m→Fin N):
    rowExponent i r.val=assignmentExponent v f↔f=(fun _=>i) ∧ r.val=totalRows v:=by
  constructor
  · intro H
    have E:f=(fun _=>i):=by
      funext j
      have G:(f j)∈occupied (assignmentExponent v f):=(occupied_iff v f (f j)).mpr ⟨j,rfl⟩
      rw [←H,row_occupied] at G
      exact Finset.mem_singleton.mp G
    refine ⟨E,?_⟩
    rw [E,assignment_constant] at H
    exact rowExponent_injective i H
  · rintro ⟨rfl,E⟩
    rw [assignment_constant,E]
theorem actual_trace_product (v:Fin m→Letter k):
    traceMap N k (word v)=∏j:Fin m,trace (v j).val:=by
  rw [word,topWord,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact aeval_X _ _
theorem exact_word_gram (v:Fin m→Letter k) (w:Fin n→Letter k):
    gram (traceMap N k (word v)) (traceMap N k (word w))=
      ∑f:Fin m→Fin N,∑g:Fin n→Fin N,
        if assignmentExponent v f=assignmentExponent w g then
          (factorialNorm (assignmentExponent v f):ℂ) else 0:=by
  classical
  rw [trace_word_expansion,trace_word_expansion,gram_sum_left]
  simp_rw [gram_sum_right,gram_monomial_one]
theorem exact_single_trace_word (r:Letter k) (v:Fin m→Letter k):
    gram (trace (N:=N) r.val) (traceMap N k (word v))=
      if r.val=totalRows v then (N:ℂ)*(rowFact r.val:ℂ) else 0:=by
  classical
  rw [trace,trace_word_expansion,gram_sum_left]
  simp_rw [gram_sum_right,rowMonomial,gram_monomial_one,exact_single_output_match,row_factorial]
  by_cases H:r.val=totalRows v
  · rw [if_pos H]
    simp only [H,and_true]
    have E(i:Fin N):(∑f:Fin m→Fin N,if f=(fun _=>i) then (rowFact (totalRows v):ℂ) else 0)=
        (rowFact (totalRows v):ℂ):=by rw [Finset.sum_ite_eq'];simp
    simp_rw [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · simp [H]
theorem exact_single_trace_pair (r s:Letter k):
    gram (trace (N:=N) r.val) (trace s.val)=
      if r=s then (N:ℂ)*(rowFact r.val:ℂ) else 0:=by
  let v:Fin 1→Letter k:=fun _=>s
  have E:=exact_single_trace_word (N:=N) r v
  rw [actual_trace_product,Fin.prod_univ_one] at E
  change gram (trace (N:=N) r.val) (trace s.val)=_ at E
  have T:totalRows v=s.val:=by simp [totalRows,v,Fin.sum_univ_one]
  rw [T] at E
  have F:r.val=s.val↔r=s:=Subtype.val_injective.eq_iff
  by_cases H:r=s
  · simpa [H] using E
  · simpa [H,show r.val≠s.val from fun e=>H (F.mp e)] using E
end AdS4CFT3.D4FluxActualBargmannTraceWordContractions
#print axioms AdS4CFT3.D4FluxActualBargmannTraceWordContractions.exact_word_gram
#print axioms AdS4CFT3.D4FluxActualBargmannTraceWordContractions.exact_single_trace_word
