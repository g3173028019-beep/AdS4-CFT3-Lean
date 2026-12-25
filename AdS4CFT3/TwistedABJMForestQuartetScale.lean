import AdS4CFT3.TwistedABJMForestPhysicalScores
import AdS4CFT3.TwistedABJMStarGenericHandleLimit
/-! # Exact product of every rescaled quartet of a forest
There are precisely two colliding chiral zeros per genuine
exceptional edge. The entire all-pair product scales by t^(2r),
where r is the actual edge count of the balanced forest. Nonedge
quartets are unchanged. The coefficient is continuous and nonzero;
no arbitrary omission of matter factors or vector-Weyl denominator. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex

private theorem compressed_pair_product {L U E:Type*}[Fintype L][Fintype U][Fintype E]
    [DecidableEq L][DecidableEq U](l:E→L)(u:E→U)
    (I:Function.Injective (fun e:E=>(l e,u e)))(f:E→ℂ):
    (∏i:L,∏j:U,compressedPair l u f i j)=∏e:E,f e:=by
  simp_rw [compressed_lower_row l u I]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro e he
  simp [eq_comm (a:=l e)]

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def edgeQuartet(e:S.EdgeVertices)(p:Chart S):ℂ:=
  if S.isAEdge e then firstChiralScale P.a P.b p.1 (D.aNormal e.1 (S.edgeIndex e) p.2)
  else secondChiralScale P.a P.b p.1 (D.bNormal e.1 (S.edgeIndex e) p.2)

def quartetScale(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S):ℂ:=
  if H:incidentAt S.edgeLower S.edgeUpper i j then D.edgeQuartet (Classical.choose H) p
  else relativeChiral P.a P.b p.1 (D.pairRatio i j p)

def scaledAllQuartets(p:Chart S):ℂ:=
  ∏i:S.LowerVertices,∏j:S.UpperVertices,D.quartetScale i j p

theorem edgeQuartet_base_nonzero(e:S.EdgeVertices):D.edgeQuartet e (0,0)≠0:=by
  unfold edgeQuartet
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    rw [first_chiral_boundary_coefficient P.a_ne P.b_ne (D.aNormal_zero_ne _ _)]
    exact div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.external_a_ne_b)) (D.aNormal_plus_one_nonzero _ _ _))
      (mul_ne_zero (mul_ne_zero P.a_ne P.b_ne) (pow_ne_zero _ (D.aNormal_zero_ne _ _)))
  · simp only [if_neg H]
    rw [second_chiral_boundary_coefficient P.a_ne P.b_ne (D.bNormal_zero_ne _ _)]
    exact div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.external_a_ne_b)) (D.bNormal_minus_one_nonzero _ _ _))
      (mul_ne_zero (mul_ne_zero P.a_ne P.b_ne) (pow_ne_zero _ (D.bNormal_zero_ne _ _)))

theorem quartetScale_base_nonzero(i:S.LowerVertices)(j:S.UpperVertices):D.quartetScale i j (0,0)≠0:=by
  unfold quartetScale
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H];exact D.edgeQuartet_base_nonzero (Classical.choose H)
  · simp only [dif_neg H]
    obtain ⟨A,B⟩:=D.nonincident_ratio_avoids i j H
    exact CollisionData.reciprocal_quartet_nonzero_at_regular_ratio P.a_ne P.b_ne
      (div_ne_zero (D.actualUpper_base_nonzero j) (D.actualLower_base_nonzero i)) A B

private theorem continuous_pair_comp {E:Type*}[TopologicalSpace E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:ContinuousAt f p)(G:ContinuousAt g p)
    (A:ContinuousAt (fun q:ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    ContinuousAt (fun q=>H (f q) (g q)) p:=
  A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prodMk G)

theorem edgeQuartet_continuous(e:S.EdgeVertices):ContinuousAt (D.edgeQuartet e) (0,0):=by
  unfold edgeQuartet
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    have A:ContinuousAt (fun p:Chart S=>D.aNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.aNormal_analytic _ _).continuousAt.comp_of_eq continuousAt_snd rfl
    apply continuous_pair_comp _ _ _ (firstChiralScale P.a P.b) continuousAt_fst A
    exact first_chiral_continuous P.a_ne (D.aNormal_zero_ne _ _)
  · simp only [if_neg H]
    have B:ContinuousAt (fun p:Chart S=>D.bNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.bNormal_analytic _ _).continuousAt.comp_of_eq continuousAt_snd rfl
    apply continuous_pair_comp _ _ _ (secondChiralScale P.a P.b) continuousAt_fst B
    exact second_chiral_continuous P.b_ne (D.bNormal_zero_ne _ _)

theorem quartetScale_continuous(i:S.LowerVertices)(j:S.UpperVertices):
    ContinuousAt (D.quartetScale i j) (0,0):=by
  unfold quartetScale
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H];exact D.edgeQuartet_continuous (Classical.choose H)
  · simp only [dif_neg H]
    apply continuous_pair_comp _ _ _ (relativeChiral P.a P.b) continuousAt_fst (D.pairRatio_analytic i j).continuousAt
    exact regular_chiral_continuous (div_ne_zero (D.actualUpper_base_nonzero j) (D.actualLower_base_nonzero i))

private theorem finite_product_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(T:Finset I)(f:I→E→ℂ)(H:∀i∈T,ContinuousAt (f i) p):
    ContinuousAt (fun x=>∏i∈T,f i x) p:=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (continuousAt_const (y:=(1:ℂ)) (x:=p))
  | insert i T h ih=>
    simp only [prod_insert h]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem scaledAllQuartets_continuous:ContinuousAt D.scaledAllQuartets (0,0):=by
  unfold scaledAllQuartets
  exact finite_product_continuous univ _ (fun i _=>finite_product_continuous univ _ (fun j _=>D.quartetScale_continuous i j))

theorem scaledAllQuartets_nonzero:D.scaledAllQuartets (0,0)≠0:=by
  apply prod_ne_zero_iff.mpr;intro i hi
  apply prod_ne_zero_iff.mpr;intro j hj
  exact D.quartetScale_base_nonzero i j

theorem exact_edge_quartet_scale(e:S.EdgeVertices)(p:Chart S)
    (L:∀(c:C)(j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (NA:∀c j,D.aNormal c j p.2≠0)(NB:∀c j,D.bNormal c j p.2≠0)
    (A:∀c j,D.aRatio c j p≠0)(B:∀c j,D.bRatio c j p≠0):
    relativeChiral P.a P.b p.1 (D.pairRatio (S.edgeLower e) (S.edgeUpper e) p)=
      p.1^2*D.edgeQuartet e p:=by
  unfold edgeQuartet
  by_cases H:S.isAEdge e
  · rw [if_pos H,D.physical_A_edge_ratio e H p L B]
    exact first_chiral_zero_order_two (a:=P.a) (b:=P.b) (t:=p.1) (u:=D.aNormal e.1 (S.edgeIndex e) p.2) P.a_ne (NA _ _)
  · rw [if_neg H,D.physical_B_edge_ratio e H p L A B]
    exact second_chiral_zero_order_two (a:=P.a) (b:=P.b) (t:=p.1) (v:=D.bNormal e.1 (S.edgeIndex e) p.2) P.b_ne (NB _ _)

theorem exact_quartet_pair_scale(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0):
    relativeChiral P.a P.b p.1 (D.pairRatio i j p)=
      compressedPair S.edgeLower S.edgeUpper (fun _=>p.1^2) i j*D.quartetScale i j p:=by
  unfold compressedPair quartetScale
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H]
    have E:=D.exact_edge_quartet_scale (Classical.choose H) p L NA NB A B
    rw [(Classical.choose_spec H).1,(Classical.choose_spec H).2] at E
    exact E
  · simp [H]

theorem exact_all_forest_quartets(p:Chart S)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0):
    (∏i:S.LowerVertices,∏j:S.UpperVertices,relativeChiral P.a P.b p.1 (D.pairRatio i j p))=
      p.1^(2*Fintype.card S.EdgeVertices)*D.scaledAllQuartets p:=by
  simp_rw [D.exact_quartet_pair_scale _ _ p L NA NB A B,prod_mul_distrib]
  rw [compressed_pair_product _ _ S.incidence_pair_injective,prod_const,card_univ,←pow_mul]
  rfl

#print axioms exact_all_forest_quartets
#print axioms scaledAllQuartets_nonzero
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

