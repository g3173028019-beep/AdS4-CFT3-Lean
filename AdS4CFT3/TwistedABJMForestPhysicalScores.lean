import AdS4CFT3.TwistedABJMForestTrueBetheGerm
import AdS4CFT3.TwistedABJMForestRankUpdate
import AdS4CFT3.TwistedABJMStarHandleExtension
/-! # Actual tangent scores of arbitrary mixed odd collision forests
The singular part has exactly one t⁻¹ pole per physical edge and
the two signed normal coefficients are those of the original
ABJM matter derivative. All off-edge scores retain the original
microscopic value and vanish only on the reciprocal boundary.
This gives the exact finite-rank signed incidence update needed
for the full physical handle; no diagonal-spacing assumption. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Filter Complex Matrix
namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def normalPoleScore(p:Chart S)(e:S.EdgeVertices):ℂ:=
  if S.isAEdge e then normalScoreA P.a P.b p.1 (D.aNormal e.1 (S.edgeIndex e) p.2)
  else normalScoreB P.a P.b p.1 (D.bNormal e.1 (S.edgeIndex e) p.2)

def regularScore(p:Chart S)(i:S.LowerVertices)(j:S.UpperVertices):ℂ:=
  if incidentAt S.edgeLower S.edgeUpper i j then 0
  else actualScore P.a P.b p.1 (D.pairRatio i j p)

theorem leftValue_nonzero(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):D.leftValue c j v≠0:=
  mul_ne_zero (D.primaryLeft_nonzero c j.val) (Complex.exp_ne_zero _)
theorem rightValue_nonzero(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):D.rightValue c j v≠0:=
  mul_ne_zero (D.primaryRight_nonzero c (j.val+1)) (Complex.exp_ne_zero _)

theorem aNormal_plus_one_nonzero(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    1+D.aNormal c j v≠0:=by
  cases E:S.excess c
  · have H:1+D.aNormal c j v=D.leftValue c j v:=by simp [aNormal,E] <;>ring
    rw [H];exact D.leftValue_nonzero c j v
  · have H:1+D.aNormal c j v=D.rightValue c j v:=by simp [aNormal,E] <;>ring
    rw [H];exact D.rightValue_nonzero c j v
theorem bNormal_minus_one_nonzero(c:C)(j:Fin (S.halfLength c))(v:Normals S.halfLength):
    1-D.bNormal c j v≠0:=by
  cases E:S.excess c
  · have H:1-D.bNormal c j v=D.rightValue c j v:=by simp [bNormal,E]
    rw [H];exact D.rightValue_nonzero c j v
  · have H:1-D.bNormal c j v=D.leftValue c j v:=by simp [bNormal,E]
    rw [H];exact D.leftValue_nonzero c j v

theorem normalPoleScore_nonzero(e:S.EdgeVertices):D.normalPoleScore (0,0) e≠0:=by
  unfold normalPoleScore
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    rw [first_score_boundary P.a_ne (D.aNormal_plus_one_nonzero _ _ _)]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (D.aNormal_zero_ne _ _))) (D.aNormal_plus_one_nonzero _ _ _)
  · simp only [if_neg H]
    rw [second_score_boundary P.b_ne (D.bNormal_minus_one_nonzero _ _ _)]
    exact div_ne_zero (pow_ne_zero _ (D.bNormal_zero_ne _ _)) (D.bNormal_minus_one_nonzero _ _ _)

private theorem continuous_pair_comp {E:Type*}[TopologicalSpace E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:ContinuousAt f p)(G:ContinuousAt g p)
    (A:ContinuousAt (fun q:ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    ContinuousAt (fun q=>H (f q) (g q)) p:=
  A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prodMk G)

theorem normalPoleScore_continuous(e:S.EdgeVertices):
    ContinuousAt (fun p:Chart S=>D.normalPoleScore p e) (0,0):=by
  unfold normalPoleScore
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    have N:ContinuousAt (fun p:Chart S=>D.aNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.aNormal_analytic _ _).continuousAt.comp_of_eq continuousAt_snd rfl
    apply continuous_pair_comp _ _ _ (normalScoreA P.a P.b) continuousAt_fst N
    exact first_score_continuous P.a_ne D.external_a_ne_b (D.aNormal_zero_ne _ _) (D.aNormal_plus_one_nonzero _ _ _)
  · simp only [if_neg H]
    have N:ContinuousAt (fun p:Chart S=>D.bNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.bNormal_analytic _ _).continuousAt.comp_of_eq continuousAt_snd rfl
    apply continuous_pair_comp _ _ _ (normalScoreB P.a P.b) continuousAt_fst N
    exact second_score_continuous P.b_ne D.external_a_ne_b (D.bNormal_zero_ne _ _) (D.bNormal_minus_one_nonzero _ _ _)

theorem regularScore_base_zero(i:S.LowerVertices)(j:S.UpperVertices):
    D.regularScore (0,0) i j=0:=by
  unfold regularScore
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp [H]
  · simp [H,actualScore]

theorem regularScore_continuous(i:S.LowerVertices)(j:S.UpperVertices):
    ContinuousAt (fun p:Chart S=>D.regularScore p i j) (0,0):=by
  unfold regularScore
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [if_pos H];exact continuousAt_const
  · simp only [if_neg H]
    obtain ⟨A,B⟩:=D.nonincident_ratio_avoids i j H
    apply continuous_pair_comp _ _ _ (actualScore P.a P.b) continuousAt_fst (D.pairRatio_analytic i j).continuousAt
    exact regular_score_continuous A B

theorem actual_edge_scaled_score(e:S.EdgeVertices)(p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (NA:∀c j,D.aNormal c j p.2≠0)(NB:∀c j,D.bNormal c j p.2≠0)
    (A:∀c j,D.aRatio c j p≠0)(B:∀c j,D.bRatio c j p≠0)
    (R:forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p)):
    p.1*tangentEdge (pairedMass P.a P.b p.1) (D.pairRatio (S.edgeLower e) (S.edgeUpper e) p)=D.normalPoleScore p e:=by
  unfold normalPoleScore
  by_cases H:S.isAEdge e
  · have E:=D.physical_A_edge_ratio e H p L B
    rw [if_pos H,E]
    have reg:regular (pairedMass P.a P.b p.1) (D.aRatio e.1 (S.edgeIndex e) p):=E ▸ R.2.2 _ _
    exact true_scaled_first_edge P.a_ne P.b_ne T (NA _ _) reg
  · have E:=D.physical_B_edge_ratio e H p L A B
    rw [if_neg H,E]
    have reg:regular (pairedMass P.a P.b p.1) (D.bRatio e.1 (S.edgeIndex e) p):=E ▸ R.2.2 _ _
    exact true_scaled_second_edge P.a_ne P.b_ne T (NB _ _) reg

theorem exact_scaled_forest_score(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S)(T:p.1≠0)
    (L:∀(c:C)(q:Fin (S.halfLength c)),D.primaryAt c q.val p≠0)
    (NA:∀c q,D.aNormal c q p.2≠0)(NB:∀c q,D.bNormal c q p.2≠0)
    (A:∀c q,D.aRatio c q p≠0)(B:∀c q,D.bRatio c q p≠0)
    (R:forestRegular (pairedMass P.a P.b p.1) (D.actualLower p) (D.actualUpper p)):
    tangentEdge (pairedMass P.a P.b p.1) (D.pairRatio i j p)=
      D.regularScore p i j+S.edgeScores (fun e=>p.1⁻¹*D.normalPoleScore p e) i j:=by
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · obtain ⟨e,X,Y⟩:=H
    have H':incidentAt S.edgeLower S.edgeUpper i j:=⟨e,X,Y⟩
    have E:=D.actual_edge_scaled_score e p T L NA NB A B R
    have R':S.edgeScores (fun e=>p.1⁻¹*D.normalPoleScore p e) i j=p.1⁻¹*D.normalPoleScore p e:=by
      rw [←X,←Y,S.edgeScores_at_edge]
    rw [regularScore,if_pos H',zero_add,R',←E,←mul_assoc,inv_mul_cancel₀ T,one_mul,X,Y]
  · rw [regularScore,if_neg H,S.edgeScores_off_edge _ i j H,add_zero]
    exact original_score_on_regular_pair P.a_ne P.b_ne (R.2.2 i j)

#print axioms exact_scaled_forest_score
#print axioms normalPoleScore_nonzero
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

