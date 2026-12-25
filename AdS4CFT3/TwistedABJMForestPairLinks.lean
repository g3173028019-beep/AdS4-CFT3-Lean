import AdS4CFT3.TwistedABJMForestChartAnalytic
import AdS4CFT3.TwistedABJMForestIncidenceProducts
/-! # The entire original microscopic matter table at a resolved forest
Every exceptional pair uses its actual firstLink or secondLink
regularization, according to the precise oriented path incidence.
Every other pair uses the original rational scattering ratio.
There is no truncation to nearest-neighbor or replacement of
nonincident scattering away from the reciprocal slice. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex Filter

namespace Shape
variable {C:Type*}[Fintype C](S:Shape C)

def edgeIndex(e:S.EdgeVertices):Fin (S.halfLength e.1):=
  Sum.elim id id e.2

@[simp] theorem edgeIndex_inl(c:C)(j:Fin (S.halfLength c)):
    S.edgeIndex ⟨c,Sum.inl j⟩=j:=rfl
@[simp] theorem edgeIndex_inr(c:C)(j:Fin (S.halfLength c)):
    S.edgeIndex ⟨c,Sum.inr j⟩=j:=rfl

theorem isAEdge_left_first(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    S.isAEdge ⟨c,Sum.inl j⟩:=by simp [isAEdge,H]
theorem notAEdge_left_second(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c)):
    ¬S.isAEdge ⟨c,Sum.inr j⟩:=by simp [isAEdge,H]
theorem notAEdge_right_first(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    ¬S.isAEdge ⟨c,Sum.inl j⟩:=by simp [isAEdge,H]
theorem isAEdge_right_second(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c)):
    S.isAEdge ⟨c,Sum.inr j⟩:=by simp [isAEdge,H]
end Shape

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

def edgeBoundary(e:S.EdgeVertices)(v:Normals S.halfLength):ℂ:=
  match e.2 with
  | .inl j=>D.leftValue e.1 j v
  | .inr j=>D.rightValue e.1 j v

def edgeRegularized(e:S.EdgeVertices)(p:Chart S):ℂ:=
  if S.isAEdge e then firstLink P.a P.b p.1 (D.aNormal e.1 (S.edgeIndex e) p.2)
  else secondLink P.a P.b p.1 (D.bNormal e.1 (S.edgeIndex e) p.2)

def regularizedLink(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S):ℂ:=
  if H:incidentAt S.edgeLower S.edgeUpper i j then edgeRegularized D (Classical.choose H) p
  else actualRatio P.a P.b p.1 (D.pairRatio i j p)

def boundaryLink(i:S.LowerVertices)(j:S.UpperVertices)(v:Normals S.halfLength):ℂ:=
  compressedPair S.edgeLower S.edgeUpper (fun e=>D.edgeBoundary e v) i j

include D in
theorem external_a_ne_b:P.a≠P.b:=by
  intro E
  have H:(P.a/P.b)^(1:ℤ)=1:=by rw [E,div_self P.b_ne,one_zpow]
  exact (by decide: (1:ℤ)≠0) (P.nonTorsion _ H)

theorem edgeBoundary_nonzero(e:S.EdgeVertices)(v:Normals S.halfLength):D.edgeBoundary e v≠0:=by
  rcases e with ⟨c,j⟩
  rcases j with j|j
  · exact mul_ne_zero (D.primaryLeft_nonzero c j.val) (Complex.exp_ne_zero _)
  · exact mul_ne_zero (D.primaryRight_nonzero c (j.val+1)) (Complex.exp_ne_zero _)

theorem edgeRegularized_zero_slice(e:S.EdgeVertices)(v:Normals S.halfLength):
    D.edgeRegularized e (0,v)=D.edgeBoundary e v:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c
  · rcases j with j|j
    · simp only [edgeRegularized,S.isAEdge_left_first c E j,if_true,S.edgeIndex_inl,
        aNormal,E,firstLink_boundary D.external_a_ne_b,edgeBoundary]
      ring
    · simp only [edgeRegularized,S.notAEdge_left_second c E j,if_false,S.edgeIndex_inr,
        bNormal,E,secondLink_boundary D.external_a_ne_b,edgeBoundary]
      ring
  · rcases j with j|j
    · simp only [edgeRegularized,S.notAEdge_right_first c E j,if_false,S.edgeIndex_inl,
        bNormal,E,secondLink_boundary D.external_a_ne_b,edgeBoundary]
      ring
    · simp only [edgeRegularized,S.isAEdge_right_second c E j,if_true,S.edgeIndex_inr,
        aNormal,E,firstLink_boundary D.external_a_ne_b,edgeBoundary]
      ring

theorem nonincident_ratio_avoids(i:S.LowerVertices)(j:S.UpperVertices)
    (H:¬incidentAt S.edgeLower S.edgeUpper i j):
    D.pairRatio i j (0,0)≠P.a∧D.pairRatio i j (0,0)≠P.b:=by
  unfold pairRatio
  rw [D.actualLower_zero,D.actualUpper_zero]
  obtain ⟨A,B⟩:=D.nonedge_all_divisors_avoided i j H
  exact ⟨fun E=>A (by linear_combination (div_eq_iff (D.lowerRoot_nz i)).mp E),
    fun E=>B (by linear_combination (div_eq_iff (D.lowerRoot_nz i)).mp E)⟩

private theorem analytic_pair_comp {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:AnalyticAt ℂ f p)(G:AnalyticAt ℂ g p)
    (A:AnalyticAt ℂ (fun q:ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    AnalyticAt ℂ (fun q=>H (f q) (g q)) p:=
  A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prod G)

theorem edgeRegularized_analytic(e:S.EdgeVertices):AnalyticAt ℂ (D.edgeRegularized e) (0,0):=by
  unfold edgeRegularized
  by_cases H:S.isAEdge e
  · simp only [if_pos H]
    have N:AnalyticAt ℂ (fun p:Chart S=>D.aNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.aNormal_analytic e.1 (S.edgeIndex e)).comp_of_eq analyticAt_snd rfl
    apply analytic_pair_comp _ _ _ (firstLink P.a P.b) analyticAt_fst N
    exact firstLink_analytic D.external_a_ne_b (D.aNormal_zero_ne e.1 (S.edgeIndex e))
  · simp only [if_neg H]
    have N:AnalyticAt ℂ (fun p:Chart S=>D.bNormal e.1 (S.edgeIndex e) p.2) (0,0):=
      (D.bNormal_analytic e.1 (S.edgeIndex e)).comp_of_eq analyticAt_snd rfl
    apply analytic_pair_comp _ _ _ (secondLink P.a P.b) analyticAt_fst N
    exact secondLink_analytic D.external_a_ne_b (D.bNormal_zero_ne e.1 (S.edgeIndex e))

theorem regularizedLink_analytic(i:S.LowerVertices)(j:S.UpperVertices):
    AnalyticAt ℂ (D.regularizedLink i j) (0,0):=by
  unfold regularizedLink
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H]
    exact D.edgeRegularized_analytic (Classical.choose H)
  · simp only [dif_neg H]
    obtain ⟨A,B⟩:=D.nonincident_ratio_avoids i j H
    apply analytic_pair_comp _ _ _ (actualRatio P.a P.b) analyticAt_fst (D.pairRatio_analytic i j)
    exact regularLink_analytic A B

theorem regularizedLink_zero_slice(i:S.LowerVertices)(j:S.UpperVertices):
    (fun v:Normals S.halfLength=>D.regularizedLink i j (0,v))=ᶠ[𝓝 0] D.boundaryLink i j:=by
  unfold regularizedLink boundaryLink compressedPair
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H]
    exact .of_forall (fun v=>D.edgeRegularized_zero_slice (Classical.choose H) v)
  · simp only [dif_neg H]
    obtain ⟨A,B⟩:=D.nonincident_ratio_avoids i j H
    have E:AnalyticAt ℂ (fun v:Normals S.halfLength=>((0:ℂ),v)) 0:=analyticAt_const.prod analyticAt_id
    have C:ContinuousAt (fun v:Normals S.halfLength=>D.pairRatio i j (0,v)) 0:=
      ((D.pairRatio_analytic i j).comp_of_eq E rfl).continuousAt
    filter_upwards [C.eventually_ne A,C.eventually_ne B] with v a b
    exact regularLink_boundary a b

theorem regularizedLink_base_nonzero(i:S.LowerVertices)(j:S.UpperVertices):D.regularizedLink i j (0,0)≠0:=by
  have E: D.regularizedLink i j (0,0)=D.boundaryLink i j 0:=(D.regularizedLink_zero_slice i j).eq_of_nhds
  rw [E]
  unfold boundaryLink compressedPair
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H];exact D.edgeBoundary_nonzero (Classical.choose H) 0
  · simp [H]

theorem actualLower_leftPrimary(c:C)(H:S.excess c=.left)(i:Fin (S.halfLength c+1))(p:Chart S):
    D.actualLower p (S.leftPrimary c H i)=D.primaryAt c i.val p:=by
  simp [actualLower,Shape.leftPrimary,H]
theorem actualUpper_leftSecondary(c:C)(H:S.excess c=.left)(j:Fin (S.halfLength c))(p:Chart S):
    D.actualUpper p (S.leftSecondary c H j)=D.secondaryAt c j p:=by
  simp [actualUpper,Shape.leftSecondary,H]
theorem actualUpper_rightPrimary(c:C)(H:S.excess c=.right)(i:Fin (S.halfLength c+1))(p:Chart S):
    D.actualUpper p (S.rightPrimary c H i)=D.primaryAt c i.val p:=by
  simp [actualUpper,Shape.rightPrimary,H]
theorem actualLower_rightSecondary(c:C)(H:S.excess c=.right)(j:Fin (S.halfLength c))(p:Chart S):
    D.actualLower p (S.rightSecondary c H j)=D.secondaryAt c j p:=by
  simp [actualLower,Shape.rightSecondary,H]

theorem physical_A_edge_ratio(e:S.EdgeVertices)(H:S.isAEdge e)(p:Chart S)
    (L:∀ (c:C) (j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (B:∀c j,D.bRatio c j p≠0):
    D.pairRatio (S.edgeLower e) (S.edgeUpper e) p=D.aRatio e.1 (S.edgeIndex e) p:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;>rcases j with j|j <;> simp [Shape.isAEdge,E] at H
  · unfold pairRatio
    rw [S.edgeLowerA_of_left c E j,S.edgeUpperA_of_left c E j,
      D.actualLower_leftPrimary c E,D.actualUpper_leftSecondary c E]
    exact D.left_primary_A_relation c E j p (L c j)
  · unfold pairRatio
    rw [S.edgeLowerA_of_right c E j,S.edgeUpperA_of_right c E j,
      D.actualLower_rightSecondary c E,D.actualUpper_rightPrimary c E]
    exact D.right_primary_A_relation c E j p (L c j) (B c j)

theorem physical_B_edge_ratio(e:S.EdgeVertices)(H:¬S.isAEdge e)(p:Chart S)
    (L:∀ (c:C) (j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (A:∀c j,D.aRatio c j p≠0)(B:∀c j,D.bRatio c j p≠0):
    D.pairRatio (S.edgeLower e) (S.edgeUpper e) p=D.bRatio e.1 (S.edgeIndex e) p:=by
  rcases e with ⟨c,j⟩
  cases E:S.excess c <;>rcases j with j|j <;> simp [Shape.isAEdge,E] at H
  · unfold pairRatio
    rw [S.edgeLowerB_of_left c E j,S.edgeUpperB_of_left c E j,
      D.actualLower_leftPrimary c E,D.actualUpper_leftSecondary c E]
    exact D.left_primary_B_relation c E j p (L c j) (A c j) (B c j)
  · unfold pairRatio
    rw [S.edgeLowerB_of_right c E j,S.edgeUpperB_of_right c E j,
      D.actualLower_rightSecondary c E,D.actualUpper_rightPrimary c E]
    exact D.right_primary_B_relation c E j p (L c j) (B c j)

theorem edgeRegularized_matches_physical(e:S.EdgeVertices)(p:Chart S)(T:p.1≠0)
    (L:∀ (c:C) (j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (NA:∀c j,D.aNormal c j p.2≠0)(NB:∀c j,D.bNormal c j p.2≠0)
    (A:∀c j,D.aRatio c j p≠0)(B:∀c j,D.bRatio c j p≠0):
    matter (pairedMass P.a P.b p.1) (D.pairRatio (S.edgeLower e) (S.edgeUpper e) p)=D.edgeRegularized e p:=by
  unfold edgeRegularized
  by_cases H:S.isAEdge e
  · rw [if_pos H,D.physical_A_edge_ratio e H p L B]
    exact firstLink_is_original P.a_ne P.b_ne T (NA _ _)
  · rw [if_neg H,D.physical_B_edge_ratio e H p L A B]
    exact secondLink_is_original P.a_ne P.b_ne T (NB _ _)

theorem regularizedLink_matches_physical(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S)(T:p.1≠0)
    (L:∀ (c:C) (j:Fin (S.halfLength c)),D.primaryAt c j.val p≠0)
    (NA:∀c j,D.aNormal c j p.2≠0)(NB:∀c j,D.bNormal c j p.2≠0)
    (A:∀c j,D.aRatio c j p≠0)(B:∀c j,D.bRatio c j p≠0):
    matter (pairedMass P.a P.b p.1) (D.pairRatio i j p)=D.regularizedLink i j p:=by
  unfold regularizedLink
  by_cases H:incidentAt S.edgeLower S.edgeUpper i j
  · simp only [dif_pos H]
    have F:=D.edgeRegularized_matches_physical (Classical.choose H) p T L NA NB A B
    rw [(Classical.choose_spec H).1,(Classical.choose_spec H).2] at F
    exact F
  · simp only [dif_neg H]
    exact microscopic_ratio_identity P.a_ne P.b_ne _ _

#print axioms regularizedLink_analytic
#print axioms regularizedLink_zero_slice
#print axioms regularizedLink_matches_physical
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

