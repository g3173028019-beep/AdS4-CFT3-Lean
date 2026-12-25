import AdS4CFT3.D4FluxActualBargmannInjectiveContractions
import Mathlib.Data.Fintype.CardEmbedding

/-! # Exact Gaussian Gram of injective distinct-color trace packets

The actual distinct-brane polynomial is the finite sum
over literal embeddings of the row labels into the N colors.
Its genuine Gaussian pairing is orthogonal between
packets of different lengths, and at fixed length m the
matrix element is
    (N)_{fall,m} × #label-preserving permutations × ∏ row!.
This includes any repeated letters and N<m (zero).
It is the exact finite-N Wick factor of the collision-free
packet rather than a generic-row or large-N assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannDistinctPacketGram
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (Row rowMonomial)
open D4FluxActualMultiflavorDistinctTraces (distinctRows rowWord)
open D4FluxActualDistinctColorTraceRecurrence (distinct)
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualTraceAssignmentLeadingRows (assignmentExponent occupied full_occupation_iff)
open D4FluxActualCartesianBargmannMonomials (factorialNorm)
open D4FluxActualBargmannTraceWordContractions (rowFact)
open D4FluxActualBargmannInjectiveContractions
  (matchingAssignments matchingPerms actualMatchEquiv matching_injective injective_factorial)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannGramLinearity (gram_sum_left gram_sum_right gram_monomial_one)
variable {N k m n:ℕ}
def packet (N:ℕ) (v:Fin m→Letter k):Polys N:=distinctRows (fun j=>(v j).val)
abbrev injectionSubtype (m N:ℕ):Type:={f:Fin m→Fin N//Function.Injective f}
def embeddingEquiv (m N:ℕ):injectionSubtype m N≃(Fin m ↪ Fin N) where
  toFun f:=⟨f.val,f.property⟩
  invFun f:=⟨f,f.injective⟩
  left_inv f:=rfl
  right_inv f:=rfl
theorem packet_expansion (N:ℕ) (v:Fin m→Letter k):
    packet N v=∑f:Fin m↪Fin N,monomial (assignmentExponent v f) 1:=by
  classical
  unfold packet distinctRows rowWord distinct
  simp_rw [rowMonomial,←monomial_sum_one,assignmentExponent]
  rw [←Finset.sum_filter]
  rw [←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  exact (Equiv.sum_comp (embeddingEquiv m N) (fun f:Fin m↪Fin N=>
    monomial (assignmentExponent v f) (1:ℂ)))
theorem different_length_gram (v:Fin m→Letter k) (w:Fin n→Letter k) (h:m≠n):
    gram (packet N v) (packet N w)=0:=by
  rw [packet_expansion,packet_expansion,gram_sum_left]
  simp_rw [gram_sum_right,gram_monomial_one]
  apply Finset.sum_eq_zero
  intro f _
  apply Finset.sum_eq_zero
  intro g _
  have E:assignmentExponent v f≠assignmentExponent w g:=by
    intro H
    have F: (occupied (assignmentExponent v f)).card=m:=(full_occupation_iff v f).mpr f.injective
    have G: (occupied (assignmentExponent w g)).card=n:=(full_occupation_iff w g).mpr g.injective
    rw [H,G] at F
    exact h F.symm
  rw [if_neg E]
abbrev matchedEmbeddings (v w:Fin m→Letter k) (f:Fin m↪Fin N):Type:=
  {g:Fin m↪Fin N//assignmentExponent v f=assignmentExponent w g}
def matchedEquiv (v w:Fin m→Letter k) (f:Fin m↪Fin N):
    matchedEmbeddings v w f≃matchingAssignments v w f where
  toFun g:=⟨g.val,g.property⟩
  invFun g:=⟨⟨g.val,matching_injective f.injective g.property⟩,g.property⟩
  left_inv g:=rfl
  right_inv g:=rfl
def matchingCount (v w:Fin m→Letter k):ℕ:=Nat.card (matchingPerms v w)
instance matched_fintype (v w:Fin m→Letter k) (f:Fin m↪Fin N):
    Fintype (matchedEmbeddings v w f):=by
  classical
  unfold matchedEmbeddings
  infer_instance
theorem exact_match_count (v w:Fin m→Letter k) (f:Fin m↪Fin N):
    Fintype.card (matchedEmbeddings v w f)=matchingCount v w:=by
  rw [←Nat.card_eq_fintype_card,matchingCount]
  exact Nat.card_congr ((matchedEquiv v w f).trans (actualMatchEquiv v w f f.injective).symm)
theorem inner_contraction (v w:Fin m→Letter k) (f:Fin m↪Fin N):
    (∑g:Fin m↪Fin N,if assignmentExponent v f=assignmentExponent w g then
      (factorialNorm (assignmentExponent v f):ℂ) else 0)=
      (matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)):=by
  classical
  rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  change (∑g:matchedEmbeddings v w f,(factorialNorm (assignmentExponent v f):ℂ))=_
  rw [Finset.sum_const,Finset.card_univ,exact_match_count,injective_factorial v f f.injective]
  push_cast
  rw [nsmul_eq_mul]
theorem exact_packet_gram (v w:Fin m→Letter k):
    gram (packet N v) (packet N w)=
      (N.descFactorial m:ℂ)*(matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)):=by
  rw [packet_expansion,packet_expansion,gram_sum_left]
  simp_rw [gram_sum_right,gram_monomial_one,inner_contraction]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  ring
end AdS4CFT3.D4FluxActualBargmannDistinctPacketGram
#print axioms AdS4CFT3.D4FluxActualBargmannDistinctPacketGram.exact_packet_gram
#print axioms AdS4CFT3.D4FluxActualBargmannDistinctPacketGram.different_length_gram
