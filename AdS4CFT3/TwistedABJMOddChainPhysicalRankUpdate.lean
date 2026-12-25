import AdS4CFT3.TwistedABJMOddChainSignedEdgeGram
import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian
/-! # Actual signed rank-one collision update of the ABJM Jacobian
Each path edge corresponds to one physical off-diagonal scattering
factor g_{ij}; in the original logarithmic rows it changes exactly
four entries, with low/upper signs −,+,−,+. All remaining scattering
factors are retained in the regular matrix. This exact matrix equality
is the bridge from the finite edge determinant lemma to the genuine
microscopic Bethe logarithmic Jacobian. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Matrix
variable {m:ℕ}

def edgeScores (d:ChainEdges m→ℂ)(i j:Fin (m+1)):ℂ:=
  ∑e:ChainEdges m,if lowerEnd e=i ∧ upperEnd e=j then d e else 0

theorem edgeScores_row_sum (d:ChainEdges m→ℂ)(i:Fin (m+1)):
    (∑j,edgeScores d i j)=∑e:ChainEdges m,if lowerEnd e=i then d e else 0:=by
  unfold edgeScores
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  by_cases H:lowerEnd e=i
  · simp [H,eq_comm (a:=upperEnd e)]
  · simp [H]

theorem edgeScores_col_sum (d:ChainEdges m→ℂ)(j:Fin (m+1)):
    (∑i,edgeScores d i j)=∑e:ChainEdges m,if upperEnd e=j then d e else 0:=by
  unfold edgeScores
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  by_cases H:upperEnd e=j
  · simp [H,eq_comm (a:=lowerEnd e)]
  · simp [H]

theorem actual_rank_update_entry (d:ChainEdges m→ℂ)(v w:ChainVertices m):
    (incidenceSum m*Matrix.diagonal d*incidenceDifference m) v w=
      ∑e:ChainEdges m,incidenceSum m v e*d e*incidenceDifference m e w:=by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem signed_edge_update (d:ChainEdges m→ℂ):
    edgeJacobian 0 (edgeScores d)=incidenceSum m*Matrix.diagonal d*incidenceDifference m:=by
  ext v w
  rw [actual_rank_update_entry]
  rcases v with i|j <;>rcases w with l|h
  · simp only [edgeJacobian,Matrix.of_apply]
    rw [edgeScores_row_sum]
    by_cases E:i=l
    · subst l
      simp only [if_pos rfl,if_true,zero_sub,←sum_neg_distrib,incidenceSum,incidenceDifference]
      apply sum_congr rfl;intro e he
      by_cases H:lowerEnd e=i
      · simp [H]
      · have H':i≠lowerEnd e:=Ne.symm H
        simp [H,H']
    · simp only [if_neg E,incidenceSum,incidenceDifference]
      symm;apply sum_eq_zero;intro e he
      by_cases H:i=lowerEnd e
      · have B:l≠lowerEnd e:=fun q=>E (H.trans q.symm)
        simp [H,B]
      · simp [H]
  · change edgeScores d i h=_
    unfold edgeScores
    simp only [incidenceSum,incidenceDifference]
    apply sum_congr rfl;intro e he
    by_cases A:lowerEnd e=i <;>by_cases B:upperEnd e=h
    · simp [A,B]
    · simp [A,B,Ne.symm B]
    · simp [A,B,Ne.symm A]
    · simp [A,B,Ne.symm A,Ne.symm B]
  · change -edgeScores d l j=_
    unfold edgeScores
    rw [←sum_neg_distrib]
    simp only [incidenceSum,incidenceDifference]
    apply sum_congr rfl;intro e he
    by_cases A:lowerEnd e=l <;>by_cases B:upperEnd e=j
    · simp [A,B]
    · simp [A,B,Ne.symm B]
    · simp [A,B,Ne.symm A]
    · simp [A,B,Ne.symm A,Ne.symm B]
  · simp only [edgeJacobian,Matrix.of_apply]
    rw [edgeScores_col_sum]
    by_cases E:j=h
    · subst h
      simp only [if_pos rfl,if_true,zero_add,incidenceSum,incidenceDifference]
      apply sum_congr rfl;intro e he
      by_cases H:upperEnd e=j
      · simp [H]
      · have H':j≠upperEnd e:=Ne.symm H
        simp [H,H']
    · simp only [if_neg E,incidenceSum,incidenceDifference]
      symm;apply sum_eq_zero;intro e he
      by_cases H:j=upperEnd e
      · have B:h≠upperEnd e:=fun q=>E (H.trans q.symm)
        simp [H,B]
      · simp [H]

theorem edgeJacobian_split_regular (k:ℂ)(a b:Fin (m+1)→Fin (m+1)→ℂ):
    edgeJacobian k (fun i j=>a i j+b i j)=edgeJacobian k a+edgeJacobian 0 b:=by
  ext v w
  rcases v with i|j <;>rcases w with l|h
  · simp only [edgeJacobian,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib,zero_sub]
    split_ifs <;>ring
  · rfl
  · simp [edgeJacobian,Matrix.of_apply,Matrix.add_apply];ring
  · simp only [edgeJacobian,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib,zero_add]
    split_ifs <;>ring

theorem full_original_collision_update (k:ℂ)(g:Fin (m+1)→Fin (m+1)→ℂ)(d:ChainEdges m→ℂ):
    edgeJacobian k (fun i j=>g i j+edgeScores d i j)=
      edgeJacobian k g+incidenceSum m*Matrix.diagonal d*incidenceDifference m:=by
  rw [edgeJacobian_split_regular,signed_edge_update]

#print axioms signed_edge_update
#print axioms full_original_collision_update
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

