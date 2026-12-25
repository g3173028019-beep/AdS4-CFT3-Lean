import AdS4CFT3.TwistedABJMForestLocalRowProducts
import AdS4CFT3.TwistedABJMOddChainSignedEdgeGram
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! # Signed incidence Gram of a finite physical collision forest
The original lower-minus-upper tangent convention dictates the
outer edge update u vᵀ with u the sum of endpoint unit vectors
and v the upper-minus-lower covector. The resulting Gram is block
diagonal by actual collision component. A right-excess chain has
the negative of the previously checked left-path Gram, not a
different determinant convention. Every local Gram is nonsingular,
including the empty-edge isolated vertex. Hence all forest edge
pole coefficients can be desingularized at once. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex Matrix

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

abbrev Vertices:=S.LowerVertices⊕S.UpperVertices

def incidenceSum:Matrix S.Vertices S.EdgeVertices ℂ:=
  fun v e=>match v with
  | .inl i=>if i=S.edgeLower e then 1 else 0
  | .inr j=>if j=S.edgeUpper e then 1 else 0

def incidenceDifference:Matrix S.EdgeVertices S.Vertices ℂ:=
  fun e v=>match v with
  | .inl i=>if i=S.edgeLower e then -1 else 0
  | .inr j=>if j=S.edgeUpper e then 1 else 0

def signedGram:Matrix S.EdgeVertices S.EdgeVertices ℂ:=S.incidenceDifference*S.incidenceSum

theorem signedGram_entry(e f:S.EdgeVertices):
    S.signedGram e f=(if S.edgeUpper e=S.edgeUpper f then 1 else 0)-
      (if S.edgeLower e=S.edgeLower f then 1 else 0):=by
  simp only [signedGram,Matrix.mul_apply,Fintype.sum_sum_type,incidenceSum,incidenceDifference]
  have L(i:S.LowerVertices):
      ((if i=S.edgeLower e then -1 else 0):ℂ)*(if i=S.edgeLower f then 1 else 0)=
      if i=S.edgeLower e then -(if S.edgeLower e=S.edgeLower f then 1 else 0) else 0:=by
    by_cases H:i=S.edgeLower e
    · by_cases h:S.edgeLower e=S.edgeLower f <;>simp [H,h]
    · simp [H]
  have U(j:S.UpperVertices):
      ((if j=S.edgeUpper e then 1 else 0):ℂ)*(if j=S.edgeUpper f then 1 else 0)=
      if j=S.edgeUpper e then (if S.edgeUpper e=S.edgeUpper f then 1 else 0) else 0:=by
    by_cases H:j=S.edgeUpper e <;>simp [H]
  simp_rw [L,U,sum_ite_eq']
  simp <;>ring

theorem gram_cross_components_zero(e f:S.EdgeVertices)(H:e.1≠f.1):S.signedGram e f=0:=by
  rw [S.signedGram_entry]
  have L:S.edgeLower e≠S.edgeLower f:=by
    intro E;apply H
    simpa only [S.edge_lower_component] using congrArg Sigma.fst E
  have U:S.edgeUpper e≠S.edgeUpper f:=by
    intro E;apply H
    simpa only [S.edge_upper_component] using congrArg Sigma.fst E
  simp [L,U]

def localGram(c:C):Matrix (OddChain.ChainEdges (S.halfLength c)) (OddChain.ChainEdges (S.halfLength c)) ℂ:=
  if S.excess c=.left then OddChain.incidenceDifference (S.halfLength c)*OddChain.incidenceSum (S.halfLength c)
  else -(OddChain.incidenceDifference (S.halfLength c)*OddChain.incidenceSum (S.halfLength c))

theorem localGram_nonzero(c:C):(S.localGram c).det≠0:=by
  unfold localGram
  by_cases H:S.excess c=.left
  · simp only [if_pos H];exact OddChain.signed_edge_gram_nonzero _
  · simp only [if_neg H,Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (OddChain.signed_edge_gram_nonzero _)

theorem same_component_left_lower(c:C)(H:S.excess c=.left)(e:OddChain.ChainEdges (S.halfLength c)):
    S.edgeLower ⟨c,e⟩=S.leftPrimary c H (OddChain.lowerEnd e):=by
  rcases e with e|e
  · rw [S.edgeLowerA_of_left c H];rfl
  · rw [S.edgeLowerB_of_left c H];rfl

theorem same_component_left_upper(c:C)(H:S.excess c=.left)(e:OddChain.ChainEdges (S.halfLength c)):
    S.edgeUpper ⟨c,e⟩=S.leftSecondary c H (Sum.elim id id e):=by
  rcases e with e|e
  · rw [S.edgeUpperA_of_left c H];rfl
  · rw [S.edgeUpperB_of_left c H];rfl

theorem same_component_right_lower(c:C)(H:S.excess c=.right)(e:OddChain.ChainEdges (S.halfLength c)):
    S.edgeLower ⟨c,e⟩=S.rightSecondary c H (Sum.elim id id e):=by
  rcases e with e|e
  · rw [S.edgeLowerB_of_right c H];rfl
  · rw [S.edgeLowerA_of_right c H];rfl

theorem same_component_right_upper(c:C)(H:S.excess c=.right)(e:OddChain.ChainEdges (S.halfLength c)):
    S.edgeUpper ⟨c,e⟩=S.rightPrimary c H (OddChain.lowerEnd e):=by
  rcases e with e|e
  · rw [S.edgeUpperB_of_right c H];rfl
  · rw [S.edgeUpperA_of_right c H];rfl

private theorem upperEnd_equal_iff {m:ℕ}(e f:OddChain.ChainEdges m):
    OddChain.upperEnd e=OddChain.upperEnd f↔Sum.elim id id e=Sum.elim id id f:=by
  rcases e with e|e <;>rcases f with f|f <;>simp [OddChain.upperEnd]

theorem signedGram_local_entry(c:C)(e f:OddChain.ChainEdges (S.halfLength c)):
    S.signedGram ⟨c,e⟩ ⟨c,f⟩=S.localGram c e f:=by
  rw [S.signedGram_entry]
  unfold localGram
  by_cases H:S.excess c=.left
  · rw [if_pos H,OddChain.edge_gram_entry]
    rw [S.same_component_left_lower c H,S.same_component_left_lower c H,
      S.same_component_left_upper c H,S.same_component_left_upper c H]
    simp only [(S.leftPrimary_injective c H).eq_iff,(S.leftSecondary_injective c H).eq_iff,upperEnd_equal_iff]
  · have R:S.excess c=.right:=by cases E:S.excess c <;>simp_all
    simp only [if_neg H,Matrix.neg_apply,OddChain.edge_gram_entry]
    rw [S.same_component_right_lower c R,S.same_component_right_lower c R,
      S.same_component_right_upper c R,S.same_component_right_upper c R]
    simp only [(S.rightPrimary_injective c R).eq_iff,(S.rightSecondary_injective c R).eq_iff,upperEnd_equal_iff]
    ring

theorem signedGram_component_mulVec(c:C)(v:S.EdgeVertices→ℂ)
    (e:OddChain.ChainEdges (S.halfLength c)):
    (S.signedGram *ᵥ v) ⟨c,e⟩=(S.localGram c *ᵥ fun f=>v ⟨c,f⟩) e:=by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  have E(d:C):
      (∑f:OddChain.ChainEdges (S.halfLength d),S.signedGram ⟨c,e⟩ ⟨d,f⟩*v ⟨d,f⟩)=
        if d=c then (∑f:OddChain.ChainEdges (S.halfLength d),S.signedGram ⟨c,e⟩ ⟨d,f⟩*v ⟨d,f⟩) else 0:=by
    by_cases H:d=c
    · simp [H]
    · simp only [if_neg H]
      apply sum_eq_zero
      intro f hf
      rw [S.gram_cross_components_zero _ _ (Ne.symm H),zero_mul]
  rw [show (∑d:C,∑f:OddChain.ChainEdges (S.halfLength d),S.signedGram ⟨c,e⟩ ⟨d,f⟩*v ⟨d,f⟩)=
      ∑d:C,if d=c then (∑f:OddChain.ChainEdges (S.halfLength d),S.signedGram ⟨c,e⟩ ⟨d,f⟩*v ⟨d,f⟩) else 0 from
      sum_congr rfl (fun d _=>E d)]
  rw [sum_ite_eq']
  simp only [mem_univ,if_true,S.signedGram_local_entry]

theorem signedGram_nonzero:S.signedGram.det≠0:=by
  intro E
  obtain ⟨v,V,H⟩:=(Matrix.exists_mulVec_eq_zero_iff (M:=S.signedGram)).mpr E
  apply V
  funext q
  have F:S.localGram q.1 *ᵥ (fun f=>v ⟨q.1,f⟩)=0:=by
    funext e
    rw [←S.signedGram_component_mulVec q.1 v e,H]
    rfl
  have Z:=Matrix.eq_zero_of_mulVec_eq_zero (S.localGram_nonzero q.1) F
  exact congrFun Z q.2

#print axioms signedGram_local_entry
#print axioms signedGram_nonzero
end Shape
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

