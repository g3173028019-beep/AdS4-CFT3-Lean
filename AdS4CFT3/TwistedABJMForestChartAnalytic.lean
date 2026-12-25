import AdS4CFT3.TwistedABJMForestResolvedChart
/-! Finite-dimensional analyticity of the actual forest chart. All
normal divisors and base holonomies have already been checked to
be nonzero. The only inverse operations in the coordinates are
therefore analytic at the resolved origin. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Complex Filter Finset

private theorem analytic_fin_product {E I:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {p:E}(T:Finset I)(f:I→E→ℂ)(H:∀i∈T,AnalyticAt ℂ (f i) p):
    AnalyticAt ℂ (fun x=>∏i∈T,f i x) p:=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (analyticAt_const (v:=(1:ℂ)) (x:=p))
  | insert i T h ih=>
    simp only [prod_insert h]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))

namespace ForestSeed
variable {N k:ℕ}{C:Type*}[Fintype C]{P:Parameters N k}{S:Shape C}(D:ForestSeed P S)

theorem leftValue_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.leftValue c j) (0:Normals S.halfLength):=by
  unfold leftValue
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (⟨c,leftLabel j⟩:Labels S.halfLength)
    :Normals S.halfLength→L[ℂ]ℂ).analyticAt _).cexp

theorem rightValue_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.rightValue c j) (0:Normals S.halfLength):=by
  unfold rightValue
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (⟨c,rightLabel j⟩:Labels S.halfLength)
    :Normals S.halfLength→L[ℂ]ℂ).analyticAt _).cexp

theorem aNormal_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.aNormal c j) (0:Normals S.halfLength):=by
  cases E:S.excess c
  · have H:D.aNormal c j=(fun v=>D.leftValue c j v-1):=by funext v;simp [aNormal,E]
    rw [H];exact (D.leftValue_analytic c j).sub analyticAt_const
  · have H:D.aNormal c j=(fun v=>D.rightValue c j v-1):=by funext v;simp [aNormal,E]
    rw [H];exact (D.rightValue_analytic c j).sub analyticAt_const

theorem bNormal_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.bNormal c j) (0:Normals S.halfLength):=by
  cases E:S.excess c
  · have H:D.bNormal c j=(fun v=>1-D.rightValue c j v):=by funext v;simp [bNormal,E]
    rw [H];exact analyticAt_const.sub (D.rightValue_analytic c j)
  · have H:D.bNormal c j=(fun v=>1-D.leftValue c j v):=by funext v;simp [bNormal,E]
    rw [H];exact analyticAt_const.sub (D.leftValue_analytic c j)

theorem aRatio_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.aRatio c j) (0,0):=by
  unfold aRatio resolvedA
  have T:AnalyticAt ℂ (fun p:Chart S=>p.1) (0,0):=analyticAt_fst
  have U:AnalyticAt ℂ (fun p:Chart S=>D.aNormal c j p.2) (0,0):=
    (D.aNormal_analytic c j).comp_of_eq analyticAt_snd rfl
  exact analyticAt_const.mul (analyticAt_const.add (T.div U (D.aNormal_zero_ne c j)))

theorem bRatio_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.bRatio c j) (0,0):=by
  unfold bRatio resolvedB
  have T:AnalyticAt ℂ (fun p:Chart S=>p.1) (0,0):=analyticAt_fst
  have U:AnalyticAt ℂ (fun p:Chart S=>D.bNormal c j p.2) (0,0):=
    (D.bNormal_analytic c j).comp_of_eq analyticAt_snd rfl
  exact analyticAt_const.mul (analyticAt_const.add (T.div U (D.bNormal_zero_ne c j)))

theorem chainStep_analytic(c:C)(i:ℕ):AnalyticAt ℂ (D.chainStep c i) (0,0):=by
  unfold chainStep
  by_cases H:i<S.halfLength c
  · simp only [dif_pos H]
    exact (D.aRatio_analytic c ⟨i,H⟩).div (D.bRatio_analytic c ⟨i,H⟩) (by rw [D.bRatio_zero_slice];exact P.b_ne)
  · simp only [dif_neg H];exact analyticAt_const

theorem primaryRoot_analytic(c:C):AnalyticAt ℂ (D.primaryRoot c) 0:=by
  unfold primaryRoot
  exact analyticAt_const.mul (((ContinuousLinearMap.proj (⟨c,rootLabel (S.halfLength c)⟩:Labels S.halfLength)
    :Normals S.halfLength→L[ℂ]ℂ).analyticAt _).div analyticAt_const (by exact_mod_cast P.level.ne')).cexp

theorem primaryAt_analytic(c:C)(i:ℕ):AnalyticAt ℂ (D.primaryAt c i) (0,0):=by
  unfold primaryAt
  have R:AnalyticAt ℂ (fun p:Chart S=>D.primaryRoot c p.2) (0,0):=
    (D.primaryRoot_analytic c).comp_of_eq analyticAt_snd rfl
  exact R.mul (analytic_fin_product (range i) (D.chainStep c) (fun j _=>D.chainStep_analytic c j))

theorem secondaryAt_analytic(c:C)(j:Fin (S.halfLength c)):
    AnalyticAt ℂ (D.secondaryAt c j) (0,0):=by
  cases E:S.excess c
  · have H:D.secondaryAt c j=(fun p=>D.aRatio c j p*D.primaryAt c j.val p):=by funext p;simp [secondaryAt,E]
    rw [H]
    exact (D.aRatio_analytic c j).mul (D.primaryAt_analytic c j.val)
  · have H:D.secondaryAt c j=(fun p=>D.primaryAt c j.val p/D.bRatio c j p):=by funext p;simp [secondaryAt,E]
    rw [H]
    exact (D.primaryAt_analytic c j.val).div (D.bRatio_analytic c j) (by rw [D.bRatio_zero_slice];exact P.b_ne)

theorem actualLower_analytic(i:S.LowerVertices):
    AnalyticAt ℂ (fun p=>D.actualLower p i) (0,0):=by
  unfold actualLower
  split_ifs
  · exact D.primaryAt_analytic i.1 i.2.val
  · exact D.secondaryAt_analytic i.1 _

theorem actualUpper_analytic(j:S.UpperVertices):
    AnalyticAt ℂ (fun p=>D.actualUpper p j) (0,0):=by
  unfold actualUpper
  split_ifs
  · exact D.primaryAt_analytic j.1 j.2.val
  · exact D.secondaryAt_analytic j.1 _

theorem actualLower_base_nonzero(i:S.LowerVertices):D.actualLower (0,0) i≠0:=by
  rw [D.actualLower_zero];exact D.lowerRoot_nz i
theorem actualUpper_base_nonzero(j:S.UpperVertices):D.actualUpper (0,0) j≠0:=by
  rw [D.actualUpper_zero];exact D.upperRoot_nz j

theorem actualLower_base_injective:Function.Injective (D.actualLower (0,0)):=by
  intro i j H;rw [D.actualLower_zero,D.actualLower_zero] at H
  exact D.lowerRoot_injective H
theorem actualUpper_base_injective:Function.Injective (D.actualUpper (0,0)):=by
  intro i j H;rw [D.actualUpper_zero,D.actualUpper_zero] at H
  exact D.upperRoot_injective H

def pairRatio(i:S.LowerVertices)(j:S.UpperVertices)(p:Chart S):ℂ:=
  D.actualUpper p j/D.actualLower p i

theorem pairRatio_analytic(i:S.LowerVertices)(j:S.UpperVertices):
    AnalyticAt ℂ (D.pairRatio i j) (0,0):=
  (D.actualUpper_analytic j).div (D.actualLower_analytic i) (D.actualLower_base_nonzero i)

theorem intercomponent_ratio_avoids(i:S.LowerVertices)(j:S.UpperVertices)(H:i.1≠j.1):
    D.pairRatio i j (0,0)≠P.a ∧ D.pairRatio i j (0,0)≠P.b:=by
  unfold pairRatio
  rw [D.actualLower_zero,D.actualUpper_zero]
  obtain ⟨A,B⟩:=D.unequal_component_no_poles i j H
  exact ⟨fun E=>A (by linear_combination (div_eq_iff (D.lowerRoot_nz i)).mp E),
    fun E=>B (by linear_combination (div_eq_iff (D.lowerRoot_nz i)).mp E)⟩

#print axioms actualLower_analytic
#print axioms intercomponent_ratio_avoids
end ForestSeed
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

