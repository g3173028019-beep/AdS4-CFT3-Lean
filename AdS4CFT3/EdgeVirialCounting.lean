import AdS4CFT3.EdgeVirialSecond
import Mathlib.Data.Finset.Prod
/-! # Finite, non-asymptotic collision Bonferroni bounds -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas Real
def edges(n:ℕ):Finset (Fin n×Fin n):=((Finset.univ:Finset (Fin n))×ˢ Finset.univ).filter fun e=>e.1<e.2
lemma edges_card(n:ℕ):(edges n).card=n.choose 2:=by simpa only [edges,Finset.card_univ,Fintype.card_fin] using Finset.card_product_filter_lt (s := (Finset.univ:Finset (Fin n)))
lemma edges_lt {n:ℕ}{e:Fin n×Fin n}(he:e∈edges n):e.1<e.2:=(Finset.mem_filter.mp he).2
lemma prod_edges {n:ℕ}(f:Fin n→Fin n→ℝ):pairProd f=∏e∈edges n,f e.1 e.2:=by simp only [edges,pairProd,Finset.prod_filter,Finset.prod_product]
lemma union_bound {α:Type*} (s:Finset α) (b:α→ℝ) (hb:∀i∈s,0≤b i ∧ b i≤1):
    0≤1-(∏i∈s,(1-b i)) ∧ 1-(∏i∈s,(1-b i))≤∑i∈s,b i:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have hs:=ih (fun i hi=>hb i (Finset.mem_insert_of_mem hi))
    have h:=hb a (Finset.mem_insert_self ..)
    have hp:0≤∏i∈s,(1-b i):=Finset.prod_nonneg fun i hi=>sub_nonneg.mpr (hb i (Finset.mem_insert_of_mem hi)).2
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    constructor
    · nlinarith only [hs.1,h.1,mul_nonneg h.1 hp]
    · nlinarith only [hs.2,mul_nonneg h.1 hs.1]
lemma quadratic_bound {α:Type*} (s:Finset α) (b:α→ℝ) (hb:∀i∈s,0≤b i ∧ b i≤1):
    (∑i∈s,b i)-(1-∏i∈s,(1-b i))≤(∑i∈s,b i)^2-∑i∈s,b i^2:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert a s ha ih=>
    have hs:=ih (fun i hi=>hb i (Finset.mem_insert_of_mem hi))
    have h:=hb a (Finset.mem_insert_self ..)
    have hU:=union_bound s b (fun i hi=>hb i (Finset.mem_insert_of_mem hi))
    have hS:0≤∑i∈s,b i:=Finset.sum_nonneg fun i hi=>(hb i (Finset.mem_insert_of_mem hi)).1
    simp only [Finset.sum_insert ha,Finset.prod_insert ha]
    nlinarith only [hs,mul_le_mul_of_nonneg_left hU.2 h.1,mul_nonneg h.1 hS]
lemma off_diagonal {α:Type*} [DecidableEq α] (s:Finset α) (b:α→ℝ):
    (∑i∈s,b i)^2-∑i∈s,b i^2=∑i∈s,∑j∈s.erase i,b i*b j:=by
  have he(i:α)(hi:i∈s):∑j∈s.erase i,b i*b j=b i*(∑j∈s,b j)-b i^2:=by
    rw [←Finset.mul_sum,←Finset.sum_erase_add _ _ hi];ring
  rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,←Finset.sum_mul,sq]
theorem bonferroni {α:Type*} [DecidableEq α](s:Finset α)(b:α→ℝ)(hb:∀i∈s,0≤b i ∧ b i≤1):
    0≤(∑i∈s,b i)-(1-∏i∈s,(1-b i)) ∧ (∑i∈s,b i)-(1-∏i∈s,(1-b i))≤∑i∈s,∑j∈s.erase i,b i*b j:=by
  refine ⟨sub_nonneg.mpr (union_bound s b hb).2,?_⟩
  rw [←off_diagonal];exact quadratic_bound s b hb
end AdS4CFT3.MassGas.Edge.Virial
