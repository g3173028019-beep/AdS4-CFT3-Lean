import AdS4CFT3.TwistedABJMOddChainChart
/-! # All physical chiral links of the odd collision path
The regularizing table uses the exact CP52 microscopic fractions
on each adjacent pole edge and the untouched original matter ratio
on every non-adjacent pair. Every external and spectator divisor is
nonzero at the seed by the actual nonresonance proof. This is the
genuine microscopic table; no substitute potential or approximate
near-neighbor ansatz is used. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Real Complex Finset Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def offRatio (i j:Fin (m+1))(p:Chart m):ℂ:=D.actualHigh p j/D.actualLow p i
def regularizedLink (i j:Fin (m+1))(p:Chart m):ℂ:=
  if h:j.val<m then
    if i.val=j.val then firstLink D.a D.b p.1 (D.aNormal ⟨j.val,h⟩ p.2)
    else if i.val=j.val+1 then secondLink D.a D.b p.1 (D.bNormal ⟨j.val,h⟩ p.2)
    else actualRatio D.a D.b p.1 (D.offRatio i j p)
  else actualRatio D.a D.b p.1 (D.offRatio i j p)
def edgeAValue(j:Fin m)(v:Normals m):ℂ:=D.leftBoundary j.val*Complex.exp (v (leftEdge j))
def edgeBValue(j:Fin m)(v:Normals m):ℂ:=D.rightBoundary (j.val+1)*Complex.exp (v (rightEdge j))
def boundaryLink (i j:Fin (m+1))(v:Normals m):ℂ:=
  if h:j.val<m then
    if i.val=j.val then D.edgeAValue ⟨j.val,h⟩ v
    else if i.val=j.val+1 then D.edgeBValue ⟨j.val,h⟩ v
    else 1
  else 1

theorem offRatio_base_avoids_chain_divisors {i j:Fin (m+1)}(h:j.val<m)
    (A:i.val≠j.val)(B:i.val≠j.val+1):
    D.offRatio i j (0,0)≠D.a ∧ D.offRatio i j (0,0)≠D.b:=by
  have E:j=(⟨j.val,h⟩:Fin m).castSucc:=Fin.ext rfl
  unfold offRatio
  rw [D.actualLow_zero,E,D.actualHigh_zero_chain]
  exact ⟨fun z=>A ((D.chain_A_edges_exact i.val j.val).mp z).symm,
    fun z=>B ((D.chain_B_edges_exact i.val j.val).mp z).symm⟩

theorem offRatio_base_avoids_spectator_divisors {i j:Fin (m+1)}(h:¬j.val<m):
    D.offRatio i j (0,0)≠D.a ∧ D.offRatio i j (0,0)≠D.b:=by
  have hi:i.val≤m:=by have z:=i.isLt;omega
  have E:j=Fin.last m:=Fin.ext (by simp only [Fin.val_last];have z:=j.isLt;omega)
  unfold offRatio;rw [E,D.actualHigh_zero_spectator,D.actualLow_zero]
  exact ⟨D.spectator_excludes_A hi,D.spectator_excludes_B hi⟩

theorem offRatio_analytic (i j:Fin (m+1)):AnalyticAt ℂ (D.offRatio i j) (0,0):=
  (D.actualHigh_analytic j).div (D.actualLow_analytic i) (D.actualLow_base_nz i)

private theorem chart_pair_composition {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:AnalyticAt ℂ f p)(G:AnalyticAt ℂ g p)
    (A:AnalyticAt ℂ (fun q : ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    AnalyticAt ℂ (fun q=>H (f q) (g q)) p:=A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prod G)

theorem firstLink_chart_analytic (j:Fin m):
    AnalyticAt ℂ (fun p:Chart m=>firstLink D.a D.b p.1 (D.aNormal j p.2)) (0,0):=by
  have T:AnalyticAt ℂ (fun p:Chart m=>p.1) (0,0):=analyticAt_fst
  have N:AnalyticAt ℂ (fun p:Chart m=>D.aNormal j p.2) (0,0):=(D.aNormal_analytic j).comp_of_eq analyticAt_snd rfl
  apply chart_pair_composition _ _ _ (firstLink D.a D.b) T N
  exact firstLink_analytic D.a_ne_b (D.aNormal_zero_ne j)

theorem secondLink_chart_analytic (j:Fin m):
    AnalyticAt ℂ (fun p:Chart m=>secondLink D.a D.b p.1 (D.bNormal j p.2)) (0,0):=by
  have T:AnalyticAt ℂ (fun p:Chart m=>p.1) (0,0):=analyticAt_fst
  have N:AnalyticAt ℂ (fun p:Chart m=>D.bNormal j p.2) (0,0):=(D.bNormal_analytic j).comp_of_eq analyticAt_snd rfl
  apply chart_pair_composition _ _ _ (secondLink D.a D.b) T N
  exact secondLink_analytic D.a_ne_b (D.bNormal_zero_ne j)

theorem regularLink_chart_analytic (i j:Fin (m+1))(P:D.offRatio i j (0,0)≠D.a)(Q:D.offRatio i j (0,0)≠D.b):
    AnalyticAt ℂ (fun p:Chart m=>actualRatio D.a D.b p.1 (D.offRatio i j p)) (0,0):=by
  have T:AnalyticAt ℂ (fun p:Chart m=>p.1) (0,0):=analyticAt_fst
  apply chart_pair_composition _ _ _ (actualRatio D.a D.b) T (D.offRatio_analytic i j)
  exact regularLink_analytic P Q

theorem regularizedLink_analytic (i j:Fin (m+1)):AnalyticAt ℂ (D.regularizedLink i j) (0,0):=by
  unfold regularizedLink
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases A:i.val=j.val
    · simp only [if_pos A]
      exact D.firstLink_chart_analytic ⟨j.val,h⟩
    · simp only [if_neg A]
      by_cases B:i.val=j.val+1
      · simp only [if_pos B]
        exact D.secondLink_chart_analytic ⟨j.val,h⟩
      · simp only [if_neg B]
        obtain ⟨P,Q⟩:=D.offRatio_base_avoids_chain_divisors h A B
        exact D.regularLink_chart_analytic i j P Q
  · simp only [dif_neg h]
    obtain ⟨P,Q⟩:=D.offRatio_base_avoids_spectator_divisors (i:=i) h
    exact D.regularLink_chart_analytic i j P Q

theorem regularizedLink_matches_boundary_near_zero (i j:Fin (m+1)):
    (fun v:Normals m=>D.regularizedLink i j (0,v))=ᶠ[𝓝 0] D.boundaryLink i j:=by
  have E:AnalyticAt ℂ (fun v:Normals m=>((0:ℂ),v)) 0:=analyticAt_const.prod analyticAt_id
  have c:ContinuousAt (fun v:Normals m=>D.offRatio i j (0,v)) 0:=
    ((D.offRatio_analytic i j).comp_of_eq E rfl).continuousAt
  have regular (P:D.offRatio i j (0,0)≠D.a)(Q:D.offRatio i j (0,0)≠D.b):
      ∀ᶠ v:Normals m in 𝓝 0,actualRatio D.a D.b 0 (D.offRatio i j (0,v))=1:=by
    filter_upwards [c.eventually_ne P,c.eventually_ne Q] with v a b
    exact regularLink_boundary a b
  unfold regularizedLink boundaryLink
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases A:i.val=j.val
    · simp only [if_pos A,firstLink_boundary D.a_ne_b,aNormal,edgeAValue]
      exact Filter.Eventually.of_forall (fun _=>by ring)
    · simp only [if_neg A]
      by_cases B:i.val=j.val+1
      · simp only [if_pos B,secondLink_boundary D.a_ne_b,bNormal,edgeBValue]
        exact Filter.Eventually.of_forall (fun _=>by ring)
      · simp only [if_neg B]
        exact regular (D.offRatio_base_avoids_chain_divisors h A B).1
          (D.offRatio_base_avoids_chain_divisors h A B).2
  · simp only [dif_neg h]
    exact regular (D.offRatio_base_avoids_spectator_divisors (i:=i) h).1
      (D.offRatio_base_avoids_spectator_divisors (i:=i) h).2

theorem regularizedLink_matches_physical (p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (U:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (i j:Fin (m+1)):
    matter (pairedMass D.a D.b p.1) (D.offRatio i j p)=D.regularizedLink i j p:=by
  unfold regularizedLink
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases I:i.val=j.val
    · rw [if_pos I]
      have E:i=j:=Fin.ext I
      have F:j=(⟨j.val,h⟩:Fin m).castSucc:=Fin.ext rfl
      subst i
      unfold offRatio
      have H:D.actualHigh p j / D.actualLow p j=D.aRatio ⟨j.val,h⟩ p:=by
        simpa only [←F] using D.actual_A_edge p ⟨j.val,h⟩ (U _)
      rw [H]
      exact firstLink_is_original D.na D.nb T (A _)
    · rw [if_neg I]
      by_cases J:i.val=j.val+1
      · rw [if_pos J]
        have E:i=(⟨j.val,h⟩:Fin m).succ:=Fin.ext J
        have F:j=(⟨j.val,h⟩:Fin m).castSucc:=Fin.ext rfl
        have v:D.lowAt j.val p≠0:=U j
        unfold offRatio
        have H:D.actualHigh p j / D.actualLow p i=D.bRatio ⟨j.val,h⟩ p:=by
          simpa only [←F,←E] using D.actual_B_edge p ⟨j.val,h⟩ v (RA _) (RB _)
        rw [H]
        exact secondLink_is_original D.na D.nb T (B _)
      · rw [if_neg J]
        exact microscopic_ratio_identity D.na D.nb _ _
  · simp only [dif_neg h]
    exact microscopic_ratio_identity D.na D.nb _ _

#print axioms regularizedLink_analytic
#print axioms regularizedLink_matches_boundary_near_zero
#print axioms regularizedLink_matches_physical
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

