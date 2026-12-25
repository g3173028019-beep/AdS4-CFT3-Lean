import AdS4CFT3.TwistedABJMOddChainPhysicalRankUpdate
import AdS4CFT3.TwistedABJMOddChainQuartetScaling
/-! # Exact all-pair score split and nonzero edge coefficient
The original tangent score on an exceptional edge is t⁻¹ times the
previously checked microscopic normal score. Every other pair retains
the exact score and tends to zero on the reciprocal surface. This is
the real signed Jacobian input of the edge determinant scaling. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter Matrix
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def normalPoleScore (p:Chart m):ChainEdges m→ℂ
  | .inl j=>normalScoreA D.a D.b p.1 (D.aNormal j p.2)
  | .inr j=>normalScoreB D.a D.b p.1 (D.bNormal j p.2)

def regularScore (p:Chart m)(i j:Fin (m+1)):ℂ:=
  if poleCount i j=1 then 0 else actualScore D.a D.b p.1 (D.offRatio i j p)

theorem normalPoleScore_nonzero(e:ChainEdges m):D.normalPoleScore (0,0) e≠0:=by
  rcases e with j|j
  · change normalScoreA D.a D.b 0 (D.aNormal j 0)≠0
    rw [first_score_boundary D.na (D.aNormal_plus_one_ne j)]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (D.aNormal_zero_ne j))) (D.aNormal_plus_one_ne j)
  · change normalScoreB D.a D.b 0 (D.bNormal j 0)≠0
    rw [second_score_boundary D.nb (D.bNormal_minus_one_ne j)]
    exact div_ne_zero (pow_ne_zero _ (D.bNormal_zero_ne j)) (D.bNormal_minus_one_ne j)

private theorem score_pair_comp {E:Type*}[TopologicalSpace E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:ContinuousAt f p)(G:ContinuousAt g p)
    (A:ContinuousAt (fun q : ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    ContinuousAt (fun q=>H (f q) (g q)) p:=
  A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prodMk G)

theorem normalPoleScore_continuous(e:ChainEdges m):
    ContinuousAt (fun p:Chart m=>D.normalPoleScore p e) (0,0):=by
  rcases e with j|j
  · change ContinuousAt (fun p:Chart m=>normalScoreA D.a D.b p.1 (D.aNormal j p.2)) (0,0)
    have N:ContinuousAt (fun p:Chart m=>D.aNormal j p.2) (0,0):=
      (D.aNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
    apply score_pair_comp _ _ _ (normalScoreA D.a D.b) continuousAt_fst N
    exact first_score_continuous D.na D.a_ne_b (D.aNormal_zero_ne j) (D.aNormal_plus_one_ne j)
  · change ContinuousAt (fun p:Chart m=>normalScoreB D.a D.b p.1 (D.bNormal j p.2)) (0,0)
    have N:ContinuousAt (fun p:Chart m=>D.bNormal j p.2) (0,0):=
      (D.bNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
    apply score_pair_comp _ _ _ (normalScoreB D.a D.b) continuousAt_fst N
    exact second_score_continuous D.nb D.a_ne_b (D.bNormal_zero_ne j) (D.bNormal_minus_one_ne j)

theorem off_poleCount_avoids_divisors (i j:Fin (m+1))(H:poleCount i j≠1):
    D.offRatio i j (0,0)≠D.a∧D.offRatio i j (0,0)≠D.b:=by
  by_cases h:j.val<m
  · have A:i.val≠j.val:=by intro E;apply H;simp [poleCount,h,E]
    have B:i.val≠j.val+1:=by intro E;apply H;simp [poleCount,h,E]
    exact D.offRatio_base_avoids_chain_divisors h A B
  · exact D.offRatio_base_avoids_spectator_divisors (i:=i) h

theorem regularScore_base_zero (i j:Fin (m+1)):D.regularScore (0,0) i j=0:=by
  unfold regularScore
  by_cases H:poleCount i j=1
  · simp [H]
  · simp [H,actualScore]

theorem regularScore_continuous(i j:Fin (m+1)):
    ContinuousAt (fun p:Chart m=>D.regularScore p i j) (0,0):=by
  unfold regularScore
  by_cases H:poleCount i j=1
  · simp only [if_pos H];exact continuousAt_const
  · simp only [if_neg H]
    obtain ⟨A,B⟩:=D.off_poleCount_avoids_divisors i j H
    apply score_pair_comp _ _ _ (actualScore D.a D.b) continuousAt_fst (D.offRatio_analytic i j).continuousAt
    exact regular_score_continuous A B

private theorem sum_left_incidence (d:ChainEdges m→ℂ)(i:Fin (m+1))(j:Fin m):
    (∑e:Fin m,if (e.castSucc:Fin (m+1))=i ∧ e.castSucc=j.castSucc then d (Sum.inl e) else 0)=
      if i=j.castSucc then d (Sum.inl j) else 0:=by
  have E(e:Fin m):((e.castSucc:Fin (m+1))=i ∧ e.castSucc=j.castSucc)↔
      e=j ∧ i=j.castSucc:=by
    constructor
    · rintro ⟨A,B⟩
      have H:e=j:=Fin.ext (congrArg (fun q:Fin (m+1)=>q.val) B)
      exact ⟨H,(H ▸ A).symm⟩
    · rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl⟩
  simp_rw [E]
  by_cases H:i=j.castSucc <;>simp [H]

private theorem sum_right_incidence (d:ChainEdges m→ℂ)(i:Fin (m+1))(j:Fin m):
    (∑e:Fin m,if (e.succ:Fin (m+1))=i ∧ e.castSucc=j.castSucc then d (Sum.inr e) else 0)=
      if i=j.succ then d (Sum.inr j) else 0:=by
  have E(e:Fin m):((e.succ:Fin (m+1))=i ∧ e.castSucc=j.castSucc)↔
      e=j ∧ i=j.succ:=by
    constructor
    · rintro ⟨A,B⟩
      have H:e=j:=Fin.ext (congrArg (fun q:Fin (m+1)=>q.val) B)
      exact ⟨H,(H ▸ A).symm⟩
    · rintro ⟨rfl,rfl⟩;exact ⟨rfl,rfl⟩
  simp_rw [E]
  by_cases H:i=j.succ <;>simp [H]

theorem edgeScores_chain_column (d:ChainEdges m→ℂ)(i:Fin (m+1))(j:Fin m):
    edgeScores d i j.castSucc=
      (if i=j.castSucc then d (Sum.inl j) else 0)+(if i=j.succ then d (Sum.inr j) else 0):=by
  simp only [edgeScores,Fintype.sum_sum_type,lowerEnd,upperEnd]
  exact congrArg₂ (·+·) (sum_left_incidence d i j) (sum_right_incidence d i j)

theorem edgeScores_spectator_column (d:ChainEdges m→ℂ)(i:Fin (m+1)):
    edgeScores d i (Fin.last m)=0:=by
  have Z(e:ChainEdges m):upperEnd e≠Fin.last m:=by
    rcases e with e|e <;>intro E
    · have H:=congrArg Fin.val E
      have Q:=e.isLt
      simp [upperEnd] at H
      omega
    · have H:=congrArg Fin.val E
      have Q:=e.isLt
      simp [upperEnd] at H
      omega
  unfold edgeScores
  simp [Z]

theorem exact_scaled_physical_chain_score (p:Chart m)(T:p.1≠0)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (R:configurationRegular (pairedMass D.a D.b p.1) (D.actualLow p) (D.actualHigh p))
    (i j:Fin (m+1)):
    tangentEdge (pairedMass D.a D.b p.1) (D.offRatio i j p)=
      D.regularScore p i j+edgeScores (fun e=>p.1⁻¹*D.normalPoleScore p e) i j:=by
  refine Fin.lastCases ?_ (fun q=>?_) j
  · rw [edgeScores_spectator_column,add_zero]
    have H:poleCount i (Fin.last m)≠1:=by simp [poleCount]
    simp only [regularScore,if_neg H]
    exact original_score_on_regular_pair D.na D.nb (R.2.2 i (Fin.last m))
  · rw [edgeScores_chain_column]
    by_cases I:i=q.castSucc
    · subst i
      have E:(q.castSucc:Fin (m+1))≠q.succ:=by intro h;have z:=congrArg Fin.val h;simp at z
      have C:poleCount q.castSucc q.castSucc=1:=by simp [poleCount,q.isLt]
      simp only [regularScore,C,if_pos rfl,if_neg E,zero_add,add_zero,normalPoleScore]
      have ratio:D.offRatio q.castSucc q.castSucc p=D.aRatio q p:=D.actual_A_edge p q (L _)
      rw [ratio]
      have reg:regular (pairedMass D.a D.b p.1) (D.aRatio q p):=ratio ▸ R.2.2 q.castSucc q.castSucc
      have H:p.1*tangentEdge (pairedMass D.a D.b p.1) (D.aRatio q p)=normalScoreA D.a D.b p.1 (D.aNormal q p.2):=
        true_scaled_first_edge (a:=D.a) (b:=D.b) (t:=p.1) (u:=D.aNormal q p.2) D.na D.nb T (A q) reg
      have E':tangentEdge (pairedMass D.a D.b p.1) (D.aRatio q p)=p.1⁻¹*normalScoreA D.a D.b p.1 (D.aNormal q p.2):=by
        rw [←H,←mul_assoc,inv_mul_cancel₀ T,one_mul]
      simpa only [if_true,zero_add,add_zero] using E'
    · simp only [if_neg I,zero_add]
      by_cases J:i=q.succ
      · subst i
        have C:poleCount q.succ q.castSucc=1:=by simp [poleCount,q.isLt]
        simp only [regularScore,C,if_pos rfl,zero_add,normalPoleScore]
        have ratio:D.offRatio q.succ q.castSucc p=D.bRatio q p:=D.actual_B_edge p q (L q.castSucc) (RA _) (RB _)
        rw [ratio]
        have reg:regular (pairedMass D.a D.b p.1) (D.bRatio q p):=ratio ▸ R.2.2 q.succ q.castSucc
        have H:p.1*tangentEdge (pairedMass D.a D.b p.1) (D.bRatio q p)=normalScoreB D.a D.b p.1 (D.bNormal q p.2):=
          true_scaled_second_edge (a:=D.a) (b:=D.b) (t:=p.1) (v:=D.bNormal q p.2) D.na D.nb T (B q) reg
        have E':tangentEdge (pairedMass D.a D.b p.1) (D.bRatio q p)=p.1⁻¹*normalScoreB D.a D.b p.1 (D.bNormal q p.2):=by
          rw [←H,←mul_assoc,inv_mul_cancel₀ T,one_mul]
        simpa only [if_true,zero_add,add_zero] using E'
      · have A':i.val≠q.val:=fun h=>I (Fin.ext h)
        have B':i.val≠q.val+1:=fun h=>J (Fin.ext h)
        have C:poleCount i q.castSucc≠1:=by simp [poleCount,q.isLt,A',B']
        simp only [regularScore,if_neg C,if_neg J,add_zero]
        exact original_score_on_regular_pair D.na D.nb (R.2.2 i q.castSucc)

#print axioms exact_scaled_physical_chain_score
#print axioms normalPoleScore_nonzero
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

