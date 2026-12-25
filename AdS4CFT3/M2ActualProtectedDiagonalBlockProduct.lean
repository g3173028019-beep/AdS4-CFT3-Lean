import AdS4CFT3.M2ActualProtectedDiagonalTraceSpace
import AdS4CFT3.M2AllRankProtectedProductCoefficients

/-! # The actual localized protected trace product is diagonal polynomial multiplication

Use the very same blockTrace, wordBlockEquiv, and blockProduct
already verified from the physical three-station localized Wick
construction. Independent actual colorings and the two disjoint
sets of slots give the genuine ordinary matrix polynomial
product, hence the diagonal restriction exactly intertwines
the original protected extremal product. No new product model
or equality of localized and compact angular norms.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualProtectedDiagonalBlockProduct
open Finset MvPolynomial
open M2AllRankTraceGram (TraceType TraceCoefficients Coloring EdgeWord edgeWord blockEquiv blockTrace mergeWord
  wordBlockEquiv edge_word_block blockProduct block_product_readout)
open M2ActualProtectedTracePolynomialFeatures (literalTrace literalOperator)
open M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix contract actual_trace_eval actual_operator_eval)
open M2ActualProtectedDiagonalTraceSpace (DiagPoly diagTrace diagMap diagonalRestrict eval_diagonalRestrict diagMap_apply)
variable {N m n:ℕ}

theorem contract_as_edge (s:TraceType n) (A:Mat N):
    contract s A=∑u:Coloring N n,∏i:Fin n,readMatrix A (edgeWord s u i):=rfl

theorem merged_product (f:Fin m→ℂ) (g:Fin n→ℂ):
    (∏i:Fin (m+n),mergeWord f g i)=(∏i:Fin m,f i)*(∏j:Fin n,g j):=by
  rw [←Equiv.prod_comp (blockEquiv m n)]
  rw [Fintype.prod_sum_type]
  simp [mergeWord,Function.comp_apply]

theorem contract_block (s:TraceType m) (t:TraceType n) (A:Mat N):
    contract (blockTrace s t) A=contract s A*contract t A:=by
  simp only [contract_as_edge]
  rw [←Equiv.sum_comp (wordBlockEquiv (Fin N) m n),Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  change (∏i:Fin (m+n),readMatrix A (edgeWord (blockTrace s t) (mergeWord u v) i))=
    (∏i:Fin m,readMatrix A (edgeWord s u i))*(∏j:Fin n,readMatrix A (edgeWord t v j))
  rw [edge_word_block]
  have H:(fun i=>readMatrix A (mergeWord (edgeWord s u) (edgeWord t v) i))=
      mergeWord (fun i=>readMatrix A (edgeWord s u i)) (fun j=>readMatrix A (edgeWord t v j)):=by
    funext i
    obtain ⟨j,rfl⟩:= (blockEquiv m n).surjective i
    cases j <;>simp [mergeWord,Function.comp_apply]
  rw [H,merged_product]

theorem literal_block_product (s:TraceType m) (t:TraceType n):
    literalTrace (N:=N) (blockTrace s t)=literalTrace s*literalTrace t:=by
  apply MvPolynomial.funext
  intro x
  let A:Mat N:=Matrix.of (fun i j=>x (i,j))
  change MvPolynomial.eval (readMatrix A) (literalTrace (blockTrace s t))=
    MvPolynomial.eval (readMatrix A) (literalTrace s*literalTrace t)
  rw [map_mul,actual_trace_eval,actual_trace_eval,actual_trace_eval,contract_block]

theorem actual_diag_block (s:TraceType m) (t:TraceType n):
    diagTrace (N:=N) (blockTrace s t)=diagTrace s*diagTrace t:=by
  unfold diagTrace
  rw [literal_block_product,map_mul]

theorem actual_diag_product (a:TraceCoefficients m) (b:TraceCoefficients n):
    diagMap N (m+n) (blockProduct a b)=diagMap N m a*diagMap N n b:=by
  apply MvPolynomial.funext
  intro v
  change MvPolynomial.eval v (diagonalRestrict (literalOperator (blockProduct a b)))=
    MvPolynomial.eval v (diagonalRestrict (literalOperator a)*diagonalRestrict (literalOperator b))
  rw [map_mul]
  simp only [eval_diagonalRestrict,actual_operator_eval]
  rw [block_product_readout,sum_mul]
  simp only [contract_block,mul_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring

end M2ActualProtectedDiagonalBlockProduct
#print axioms AdS4CFT3.M2ActualProtectedDiagonalBlockProduct.actual_diag_product
