import AdS4CFT3.M2AllRankProtectedTraceGramCore

/-! # Actual two-slot trace self features, with repeated colors retained

Both original degree-two trace permutations (identity and
transposition) commute with every slot permutation. Hence
for each original color word and each of the two sewing
permutations the matching color word is unique. The true
self trace feature equals 2, including coincident colors.
The resulting sewn-pair diagonal normalization is exact.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2ActualDegreeTwoTraceSelfFeature
open Finset
open M2AllRankTraceGram (TraceType Coloring EdgeWord edgeWord symCount traceFeature sewnPair)
variable {N:ℕ}

theorem two_perm_commute (s p:TraceType 2):s*p=p*s:=by
  revert s p
  decide

theorem edgeWord_injective (s:TraceType 2):Function.Injective (edgeWord (N:=N) s):=by
  intro u v E
  funext i
  exact congrArg Prod.fst (congrFun E i)

theorem two_edge_relabel (s p:TraceType 2) (u:Coloring N 2):
    edgeWord s (u∘p)=edgeWord s u∘p:=by
  funext i
  have E:=congrArg (fun q:TraceType 2=>q i) (two_perm_commute s p)
  change (u (p i),u (p (s i)))=(u (p i),u (s (p i)))
  change s (p i)=p (s i) at E
  rw [E]

def relabel (p:TraceType 2): Coloring N 2≃Coloring N 2 where
  toFun u:=u∘p
  invFun u:=u∘p.symm
  left_inv u:=by funext i;simp
  right_inv u:=by funext i;simp

theorem actual_two_slot_self_feature (s:TraceType 2) (v:Coloring N 2):
    traceFeature s (edgeWord s v)=2:=by
  unfold traceFeature symCount
  rw [sum_comm]
  have E (p:TraceType 2):
      (∑u:Coloring N 2,if edgeWord s u∘p=edgeWord s v then (1:ℝ) else 0)=1:=by
    simp_rw [←two_edge_relabel,(edgeWord_injective s).eq_iff]
    change (∑u:Coloring N 2,if relabel p u=v then (1:ℝ) else 0)=1
    rw [←Equiv.sum_comp (relabel (N:=N) p).symm]
    simp only [Equiv.apply_symm_apply]
    rw [sum_eq_single v]
    · simp
    · intro u _ H;simp [H]
    · simp
  simp_rw [E]
  norm_num [Fintype.card_perm]

theorem actual_two_slot_sewn_self (W:EdgeWord N 2→ℝ) (s:TraceType 2):
    sewnPair W s s=2*(∑u:Coloring N 2,W (edgeWord s u)):=by
  unfold sewnPair
  simp_rw [actual_two_slot_self_feature,←Finset.sum_mul]
  rw [mul_comm]

end M2ActualDegreeTwoTraceSelfFeature
#print axioms AdS4CFT3.M2ActualDegreeTwoTraceSelfFeature.actual_two_slot_sewn_self
