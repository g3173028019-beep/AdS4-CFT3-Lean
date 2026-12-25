import AdS4CFT3.TwistedABJMForestSignedGram
import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian
/-! # Full physical bipartite log Jacobian and signed forest pole update
The original lower/upper logarithmic derivative is written on the
two dependent forest color sets, then related exactly to the
original equal-rank Fin N matrix by independent color relabeling.
Every exceptional pair gives the corresponding incidence update,
including all left and right excess components, while every other
score remains in the complementary matrix. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Matrix Complex

variable {L U:Type*}[Fintype L][Fintype U]

def bipartiteJacobian(k:ℂ)(g:L→U→ℂ):Matrix (L⊕U) (L⊕U) ℂ:=Matrix.of fun i j=>match i,j with
  | .inl a,.inl b=>if a=b then k-∑v:U,g a v else 0
  | .inl a,.inr b=>g a b
  | .inr a,.inl b=> -g b a
  | .inr a,.inr b=>if a=b then k+∑v:L,g v a else 0

theorem bipartite_original_relabel {J:Type*}[Fintype J](e:J≃L)(f:J≃U)
    (k:ℂ)(g:L→U→ℂ):
    edgeJacobian k (fun i j=>g (e i) (f j))=
      (bipartiteJacobian k g).submatrix (Equiv.sumCongr e f) (Equiv.sumCongr e f):=by
  ext i j
  rcases i with i|i <;>rcases j with j|j
  · simp only [edgeJacobian,bipartiteJacobian,Matrix.of_apply,Matrix.submatrix_apply,Equiv.sumCongr_apply,Sum.map_inl,
      e.injective.eq_iff]
    rw [Equiv.sum_comp f (fun z=>g (e i) z)]
  · rfl
  · rfl
  · simp only [edgeJacobian,bipartiteJacobian,Matrix.of_apply,Matrix.submatrix_apply,Equiv.sumCongr_apply,Sum.map_inr,
      f.injective.eq_iff]
    rw [Equiv.sum_comp e (fun z=>g z (f i))]

theorem bipartite_original_det {J:Type*}[Fintype J][DecidableEq J][DecidableEq L][DecidableEq U](e:J≃L)(f:J≃U)
    (k:ℂ)(Y:Flavors)(x:L→ℂ)(y:U→ℂ):
    (originalLogJacobian k Y (x∘e) (y∘f)).det=
      (bipartiteJacobian k (fun i j=>tangentEdge Y (y j/x i))).det:=by
  unfold originalLogJacobian
  simp only [Function.comp_apply]
  rw [bipartite_original_relabel e f k (fun i j=>tangentEdge Y (y j/x i))]
  exact Matrix.det_submatrix_equiv_self _ _

theorem bipartite_split(k:ℂ)(a b:L→U→ℂ):
    bipartiteJacobian k (fun i j=>a i j+b i j)=bipartiteJacobian k a+bipartiteJacobian 0 b:=by
  ext v w
  rcases v with i|j <;>rcases w with l|h
  · simp only [bipartiteJacobian,Matrix.of_apply,Matrix.add_apply,sum_add_distrib,zero_sub]
    split_ifs <;>ring
  · rfl
  · simp [bipartiteJacobian,Matrix.of_apply,Matrix.add_apply];ring
  · simp only [bipartiteJacobian,Matrix.of_apply,Matrix.add_apply,sum_add_distrib,zero_add]
    split_ifs <;>ring

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

def edgeScores(d:S.EdgeVertices→ℂ)(i:S.LowerVertices)(j:S.UpperVertices):ℂ:=
  ∑e:S.EdgeVertices,if S.edgeLower e=i∧S.edgeUpper e=j then d e else 0

theorem edgeScores_lower_sum(d:S.EdgeVertices→ℂ)(i:S.LowerVertices):
    (∑j:S.UpperVertices,S.edgeScores d i j)=∑e:S.EdgeVertices,if S.edgeLower e=i then d e else 0:=by
  unfold edgeScores
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  by_cases H:S.edgeLower e=i
  · simp [H,eq_comm (a:=S.edgeUpper e)]
  · simp [H]

theorem edgeScores_upper_sum(d:S.EdgeVertices→ℂ)(j:S.UpperVertices):
    (∑i:S.LowerVertices,S.edgeScores d i j)=∑e:S.EdgeVertices,if S.edgeUpper e=j then d e else 0:=by
  unfold edgeScores
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  by_cases H:S.edgeUpper e=j
  · simp [H,eq_comm (a:=S.edgeLower e)]
  · simp [H]

theorem edge_update_entry(d:S.EdgeVertices→ℂ)(v w:S.Vertices):
    (S.incidenceSum*Matrix.diagonal d*S.incidenceDifference) v w=
      ∑e:S.EdgeVertices,S.incidenceSum v e*d e*S.incidenceDifference e w:=by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem actual_forest_rank_update(d:S.EdgeVertices→ℂ):
    bipartiteJacobian 0 (S.edgeScores d)=S.incidenceSum*Matrix.diagonal d*S.incidenceDifference:=by
  ext v w
  rw [S.edge_update_entry]
  rcases v with i|j <;>rcases w with l|h
  · simp only [bipartiteJacobian,Matrix.of_apply]
    rw [S.edgeScores_lower_sum]
    by_cases E:i=l
    · subst l
      simp only [if_pos rfl,if_true,zero_sub,←sum_neg_distrib,incidenceSum,incidenceDifference]
      apply sum_congr rfl;intro e he
      by_cases H:S.edgeLower e=i
      · simp [H]
      · simp [H,Ne.symm H]
    · simp only [if_neg E,incidenceSum,incidenceDifference]
      symm;apply sum_eq_zero;intro e he
      by_cases H:i=S.edgeLower e
      · have B:l≠S.edgeLower e:=fun q=>E (H.trans q.symm)
        simp [H,B]
      · simp [H]
  · change S.edgeScores d i h=_
    unfold edgeScores
    simp only [incidenceSum,incidenceDifference]
    apply sum_congr rfl;intro e he
    by_cases A:S.edgeLower e=i <;>by_cases B:S.edgeUpper e=h
    · simp [A,B]
    · simp [A,B,Ne.symm B]
    · simp [A,B,Ne.symm A]
    · simp [A,B,Ne.symm A,Ne.symm B]
  · change -S.edgeScores d l j=_
    unfold edgeScores
    rw [←sum_neg_distrib]
    simp only [incidenceSum,incidenceDifference]
    apply sum_congr rfl;intro e he
    by_cases A:S.edgeLower e=l <;>by_cases B:S.edgeUpper e=j
    · simp [A,B]
    · simp [A,B,Ne.symm B]
    · simp [A,B,Ne.symm A]
    · simp [A,B,Ne.symm A,Ne.symm B]
  · simp only [bipartiteJacobian,Matrix.of_apply]
    rw [S.edgeScores_upper_sum]
    by_cases E:j=h
    · subst h
      simp only [if_pos rfl,if_true,zero_add,incidenceSum,incidenceDifference]
      apply sum_congr rfl;intro e he
      by_cases H:S.edgeUpper e=j
      · simp [H]
      · simp [H,Ne.symm H]
    · simp only [if_neg E,incidenceSum,incidenceDifference]
      symm;apply sum_eq_zero;intro e he
      by_cases H:j=S.edgeUpper e
      · have B:h≠S.edgeUpper e:=fun q=>E (H.trans q.symm)
        simp [H,B]
      · simp [H]

theorem full_forest_logJacobian_split(k:ℂ)(g:S.LowerVertices→S.UpperVertices→ℂ)(d:S.EdgeVertices→ℂ):
    bipartiteJacobian k (fun i j=>g i j+S.edgeScores d i j)=
      bipartiteJacobian k g+S.incidenceSum*Matrix.diagonal d*S.incidenceDifference:=by
  rw [bipartite_split,S.actual_forest_rank_update]

/-- The edge score sum is exactly the single exceptional value,
or zero if no incident edge. This is the additive counterpart
of the verified pair-product compression. -/
theorem edgeScores_at_edge(d:S.EdgeVertices→ℂ)(e:S.EdgeVertices):
    S.edgeScores d (S.edgeLower e) (S.edgeUpper e)=d e:=by
  unfold edgeScores
  have E(f:S.EdgeVertices):(S.edgeLower f=S.edgeLower e∧S.edgeUpper f=S.edgeUpper e)↔f=e:=by
    constructor
    · rintro ⟨L,U⟩
      exact S.incidence_pair_injective (Prod.ext L U)
    · rintro rfl;exact ⟨rfl,rfl⟩
  simp_rw [E]
  simp
theorem edgeScores_off_edge(d:S.EdgeVertices→ℂ)(i:S.LowerVertices)(j:S.UpperVertices)
    (H:¬incidentAt S.edgeLower S.edgeUpper i j):S.edgeScores d i j=0:=by
  unfold edgeScores
  apply sum_eq_zero
  intro e he
  have Z:¬(S.edgeLower e=i∧S.edgeUpper e=j):=fun q=>H ⟨e,q⟩
  simp [Z]

#print axioms actual_forest_rank_update
#print axioms full_forest_logJacobian_split
end Shape
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

