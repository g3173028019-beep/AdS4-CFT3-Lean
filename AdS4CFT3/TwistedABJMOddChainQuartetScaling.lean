import AdS4CFT3.TwistedABJMOddChainPhysicalLinks
import AdS4CFT3.TwistedABJMStarGenericHandleLimit
/-! # Full chiral quartet desingularization for the long odd chain
At each of the 2m physical resonant pairs there are exactly two
chiral zeros. Every non-adjacent ratio uses the untouched original
quartet. The all-pair product therefore equals t^(4m) times a
continuous, nonzero boundary coefficient; the number of zeros is
the actual bipartite incidence count, including no spectator zeros. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Finset Complex Filter
namespace ChainSeed
variable {m k:ℕ}(D:ChainSeed m k)

def quartetScale(i j:Fin (m+1))(p:Chart m):ℂ:=
  if h:j.val<m then
    if i.val=j.val then firstChiralScale D.a D.b p.1 (D.aNormal ⟨j.val,h⟩ p.2)
    else if i.val=j.val+1 then secondChiralScale D.a D.b p.1 (D.bNormal ⟨j.val,h⟩ p.2)
    else relativeChiral D.a D.b p.1 (D.offRatio i j p)
  else relativeChiral D.a D.b p.1 (D.offRatio i j p)

def poleCount (i j:Fin (m+1)):ℕ:=
  if j.val<m ∧ (i.val=j.val ∨ i.val=j.val+1) then 1 else 0

theorem aNormal_plus_one_ne (j:Fin m):1+D.aNormal j 0≠0:=by
  have E:1+D.aNormal j 0=D.leftBoundary j.val:=by simp [aNormal] <;>ring
  rw [E];exact D.left_boundary_nonzero _
theorem bNormal_minus_one_ne (j:Fin m):1-D.bNormal j 0≠0:=by
  have E:1-D.bNormal j 0=D.rightBoundary (j.val+1):=by simp [bNormal] <;>ring
  rw [E];exact D.right_boundary_nonzero _

theorem first_quartet_scale_base_nonzero(j:Fin m):
    firstChiralScale D.a D.b 0 (D.aNormal j 0)≠0:=by
  rw [first_chiral_boundary_coefficient D.na D.nb (D.aNormal_zero_ne j)]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.a_ne_b)) (D.aNormal_plus_one_ne j))
    (mul_ne_zero (mul_ne_zero D.na D.nb) (pow_ne_zero _ (D.aNormal_zero_ne j)))
theorem second_quartet_scale_base_nonzero(j:Fin m):
    secondChiralScale D.a D.b 0 (D.bNormal j 0)≠0:=by
  rw [second_chiral_boundary_coefficient D.na D.nb (D.bNormal_zero_ne j)]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr D.a_ne_b)) (D.bNormal_minus_one_ne j))
    (mul_ne_zero (mul_ne_zero D.na D.nb) (pow_ne_zero _ (D.bNormal_zero_ne j)))

theorem regular_quartet_base_nonzero(i j:Fin (m+1))
    (A:D.offRatio i j (0,0)≠D.a)(B:D.offRatio i j (0,0)≠D.b):
    relativeChiral D.a D.b 0 (D.offRatio i j (0,0))≠0:=
  CollisionData.reciprocal_quartet_nonzero_at_regular_ratio D.na D.nb
    (div_ne_zero (D.actualHigh_base_nz j) (D.actualLow_base_nz i)) A B

theorem quartetScale_base_nonzero(i j:Fin (m+1)):D.quartetScale i j (0,0)≠0:=by
  unfold quartetScale
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases A:i.val=j.val
    · simp only [if_pos A];exact D.first_quartet_scale_base_nonzero ⟨j.val,h⟩
    · simp only [if_neg A]
      by_cases B:i.val=j.val+1
      · simp only [if_pos B];exact D.second_quartet_scale_base_nonzero ⟨j.val,h⟩
      · simp only [if_neg B]
        obtain ⟨P,Q⟩:=D.offRatio_base_avoids_chain_divisors h A B
        exact D.regular_quartet_base_nonzero i j P Q
  · simp only [dif_neg h]
    obtain ⟨P,Q⟩:=D.offRatio_base_avoids_spectator_divisors (i:=i) h
    exact D.regular_quartet_base_nonzero i j P Q

private theorem continuous_chart_pair {E:Type*}[TopologicalSpace E]
    (f g:E→ℂ)(p:E)(H:ℂ→ℂ→ℂ)
    (F:ContinuousAt f p)(G:ContinuousAt g p)
    (A:ContinuousAt (fun q : ℂ × ℂ=>H q.1 q.2) (f p,g p)):
    ContinuousAt (fun q=>H (f q) (g q)) p:=
  A.comp (f:=fun x:E=>(f x,g x)) (x:=p) (F.prodMk G)

theorem first_quartet_chart_continuous(j:Fin m):
    ContinuousAt (fun p:Chart m=>firstChiralScale D.a D.b p.1 (D.aNormal j p.2)) (0,0):=by
  have N:ContinuousAt (fun p:Chart m=>D.aNormal j p.2) (0,0):=
    (D.aNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
  apply continuous_chart_pair _ _ _ (firstChiralScale D.a D.b) continuousAt_fst N
  exact first_chiral_continuous D.na (D.aNormal_zero_ne j)

theorem second_quartet_chart_continuous(j:Fin m):
    ContinuousAt (fun p:Chart m=>secondChiralScale D.a D.b p.1 (D.bNormal j p.2)) (0,0):=by
  have N:ContinuousAt (fun p:Chart m=>D.bNormal j p.2) (0,0):=
    (D.bNormal_analytic j).continuousAt.comp_of_eq continuousAt_snd rfl
  apply continuous_chart_pair _ _ _ (secondChiralScale D.a D.b) continuousAt_fst N
  exact second_chiral_continuous D.nb (D.bNormal_zero_ne j)

theorem regular_quartet_chart_continuous(i j:Fin (m+1)):
    ContinuousAt (fun p:Chart m=>relativeChiral D.a D.b p.1 (D.offRatio i j p)) (0,0):=by
  apply continuous_chart_pair _ _ _ (relativeChiral D.a D.b) continuousAt_fst (D.offRatio_analytic i j).continuousAt
  exact regular_chiral_continuous (div_ne_zero (D.actualHigh_base_nz j) (D.actualLow_base_nz i))

theorem quartetScale_continuous(i j:Fin (m+1)):
    ContinuousAt (D.quartetScale i j) (0,0):=by
  unfold quartetScale
  by_cases h:j.val<m
  · simp only [dif_pos h]
    by_cases A:i.val=j.val
    · simp only [if_pos A];exact D.first_quartet_chart_continuous ⟨j.val,h⟩
    · simp only [if_neg A]
      by_cases B:i.val=j.val+1
      · simp only [if_pos B];exact D.second_quartet_chart_continuous ⟨j.val,h⟩
      · simp only [if_neg B];exact D.regular_quartet_chart_continuous i j
  · simp only [dif_neg h];exact D.regular_quartet_chart_continuous i j

theorem poleCount_chain_column(j:Fin m):
    (∑i:Fin (m+1),poleCount i j.castSucc)=2:=by
  have E(i:Fin (m+1)):poleCount i j.castSucc=
      (if i=j.castSucc then 1 else 0)+(if i=j.succ then 1 else 0):=by
    unfold poleCount
    simp only [Fin.val_castSucc,j.isLt,true_and]
    by_cases A:i=j.castSucc
    · subst i
      have NE:(j.castSucc:Fin (m+1))≠j.succ:=by intro h;have E:=congrArg Fin.val h;simp at E
      simp [NE]
    · have A':i.val≠j.val:=fun h=>A (Fin.ext h)
      by_cases B:i=j.succ
      · subst i;simp [A]
      · have B':i.val≠j.val+1:=fun h=>B (Fin.ext h)
        simp [A,A',B,B']
  simp_rw [E,sum_add_distrib]
  simp

theorem total_collision_count (m:ℕ):
    (∑i:Fin (m+1),∑j:Fin (m+1),poleCount i j)=2*m:=by
  rw [sum_comm,Fin.sum_univ_castSucc]
  have S:(∑i:Fin (m+1),poleCount i (Fin.last m))=0:=by simp [poleCount]
  rw [S,add_zero]
  simp [poleCount_chain_column] <;>omega

theorem quartetScale_true (p:Chart m)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0)
    (i j:Fin (m+1)):
    relativeChiral D.a D.b p.1 (D.offRatio i j p)=p.1^(2*poleCount i j)*D.quartetScale i j p:=by
  refine Fin.lastCases ?_ (fun q=>?_) j
  · have C:poleCount i (Fin.last m)=0:=by simp [poleCount]
    have H:D.quartetScale i (Fin.last m) p=relativeChiral D.a D.b p.1 (D.offRatio i (Fin.last m) p):=by simp [quartetScale]
    rw [C,H,mul_zero,pow_zero,one_mul]
  · by_cases I:i=q.castSucc
    · subst i
      have C:poleCount q.castSucc q.castSucc=1:=by simp [poleCount,q.isLt]
      have H:D.quartetScale q.castSucc q.castSucc p=firstChiralScale D.a D.b p.1 (D.aNormal q p.2):=by
        simp [quartetScale,q.isLt]
      have ratio:D.offRatio q.castSucc q.castSucc p=D.aRatio q p:=D.actual_A_edge p q (L _)
      rw [C,H,ratio,mul_one]
      exact first_chiral_zero_order_two (a:=D.a) (b:=D.b) (t:=p.1) (u:=D.aNormal q p.2) D.na (A q)
    · by_cases J:i=q.succ
      · subst i
        have C:poleCount q.succ q.castSucc=1:=by simp [poleCount,q.isLt]
        have H:D.quartetScale q.succ q.castSucc p=secondChiralScale D.a D.b p.1 (D.bNormal q p.2):=by
          simp [quartetScale,q.isLt]
        have ratio:D.offRatio q.succ q.castSucc p=D.bRatio q p:=D.actual_B_edge p q (L q.castSucc) (RA q) (RB q)
        rw [C,H,ratio,mul_one]
        exact second_chiral_zero_order_two (a:=D.a) (b:=D.b) (t:=p.1) (v:=D.bNormal q p.2) D.nb (B q)
      · have A':i.val≠q.val:=fun h=>I (Fin.ext h)
        have B':i.val≠q.val+1:=fun h=>J (Fin.ext h)
        have C:poleCount i q.castSucc=0:=by simp [poleCount,q.isLt,A',B']
        have H:D.quartetScale i q.castSucc p=relativeChiral D.a D.b p.1 (D.offRatio i q.castSucc p):=by
          simp [quartetScale,q.isLt,A',B']
        rw [C,H,mul_zero,pow_zero,one_mul]

def scaledAllQuartets(p:Chart m):ℂ:=∏i:Fin (m+1),∏j:Fin (m+1),D.quartetScale i j p
theorem scaledAllQuartets_nonzero:D.scaledAllQuartets (0,0)≠0:=by
  apply prod_ne_zero_iff.mpr;intro i hi
  apply prod_ne_zero_iff.mpr;intro j hj
  exact D.quartetScale_base_nonzero i j
private theorem finite_product_continuous {E I:Type*}[TopologicalSpace E]
    {p:E}(S:Finset I)(f:I→E→ℂ)(H:∀i∈S,ContinuousAt (f i) p):
    ContinuousAt (fun t=>∏i∈S,f i t) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa only [prod_empty] using (continuousAt_const (y:=(1:ℂ)) (x:=p))
  | insert i S hi ih=>
    simp only [prod_insert hi]
    exact (H i (mem_insert_self _ _)).mul (ih (fun j hj=>H j (mem_insert_of_mem hj)))
theorem scaledAllQuartets_continuous:ContinuousAt D.scaledAllQuartets (0,0):=by
  unfold scaledAllQuartets
  exact finite_product_continuous univ _ (fun i _=>finite_product_continuous univ _ (fun j _=>D.quartetScale_continuous i j))

theorem actual_all_quartet_scaling (p:Chart m)
    (A:∀j,D.aNormal j p.2≠0)(B:∀j,D.bNormal j p.2≠0)
    (L:∀i,D.actualLow p i≠0)(RA:∀j,D.aRatio j p≠0)(RB:∀j,D.bRatio j p≠0):
    (∏i:Fin (m+1),∏j:Fin (m+1),relativeChiral D.a D.b p.1 (D.offRatio i j p))=
      p.1^(4*m)*D.scaledAllQuartets p:=by
  simp_rw [D.quartetScale_true p A B L RA RB,prod_mul_distrib]
  unfold scaledAllQuartets
  have E:(∏i:Fin (m+1),∏j:Fin (m+1),p.1^(2*poleCount i j))=p.1^(4*m):=by
    simp_rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [←Finset.mul_sum]
    rw [total_collision_count]
    congr 1;ring
  rw [E]

#print axioms actual_all_quartet_scaling
#print axioms scaledAllQuartets_nonzero
end ChainSeed
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

