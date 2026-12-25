import AdS4CFT3.M2AllRankProtectedStressEightSlotInventory
/-! Site-preserving swaps of the two slots at each trace transport the
literal physical color deltas and leader product. No factorization or
large-rank approximation: this is a bijective change of coloring. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankProtectedStressEightSlot
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
variable {N:ℕ}

lemma matching_transport (k:Fin 60) (i:Fin 8):
    (sewingOfRow k).val (localPerm k i)=localPerm k ((canonicalSewing (shape k)).val i):=
  row_conjugate k i
lemma site_transport (k:Fin 60) (i:Fin 8):
    stressNetwork.site (localPerm k i)=stressNetwork.site i:=swap_site k i
lemma loop_transport (k:Fin 60) (i:Fin 8):
    stressNetwork.loop (localPerm k i)=localPerm k (stressNetwork.loop i):=swap_commutes k i

def colorPerm (k:Fin 60):Coloring N 8≃Coloring N 8 where
  toFun u:=u ∘ localPerm k
  invFun u:=u ∘ localPerm k
  left_inv u:=by funext i; exact congrArg u (swap_involution k i)
  right_inv u:=by funext i; exact congrArg u (swap_involution k i)
lemma color_transport (k:Fin 60) (u:Coloring N 8) (i:Fin 8):
    colorPerm k u (localPerm k i)=u i:=congrArg u (swap_involution k i)

theorem valid_transport (k:Fin 60) (u:Coloring N 8):
    validColors stressNetwork (sewingOfRow k) (colorPerm k u) ↔
    validColors stressNetwork (canonicalSewing (shape k)) u :=by
  constructor
  · intro H i
    simpa only [matching_transport,loop_transport,color_transport] using H (localPerm k i)
  · intro H j
    obtain ⟨i,rfl⟩:∃i,localPerm k i=j:=(localPerm k).surjective j
    simpa only [matching_transport,loop_transport,color_transport] using H i

lemma leader_transport (k:Fin 60) (i:Fin 8):
    localPerm k i ∈ leaders (sewingOfRow k) ↔ i ∈ leaders (canonicalSewing (shape k)) :=by
  simp only [leaders,mem_filter,mem_univ,true_and,matching_transport]
  have A:site i≠site ((canonicalSewing (shape k)).val i):=Ne.symm (canonical_cross _ i)
  have B:site (localPerm k i)≠site (localPerm k ((canonicalSewing (shape k)).val i)):=by
    change stressNetwork.site (localPerm k i)≠stressNetwork.site (localPerm k ((canonicalSewing (shape k)).val i))
    rw [site_transport,site_transport]
    exact A
  rw [site_order _ _ B,site_order _ _ A]
  change stressNetwork.site (localPerm k i)<stressNetwork.site (localPerm k ((canonicalSewing (shape k)).val i)) ↔ _
  rw [site_transport,site_transport]
  rfl

lemma leaders_transport (k:Fin 60):
    leaders (sewingOfRow k)=(leaders (canonicalSewing (shape k))).map (localPerm k).toEmbedding:=by
  ext j
  obtain ⟨i,rfl⟩:∃i,localPerm k i=j:=(localPerm k).surjective j
  rw [leader_transport]
  constructor
  · intro H;exact mem_map.mpr ⟨i,H,rfl⟩
  · intro H;obtain ⟨a,ha,eq⟩:=mem_map.mp H
    exact (localPerm k).injective eq ▸ ha

theorem graph_transport (x:Fin N→ℝ) (y:Fin 4→Spinor) (k:Fin 60) (u:Coloring N 8):
    topologicalGraph x stressNetwork y (sewingOfRow k) (colorPerm k u)=
    topologicalGraph x stressNetwork y (canonicalSewing (shape k)) u:=by
  unfold topologicalGraph
  rw [leaders_transport,prod_map]
  apply prod_congr rfl
  intro i _
  change kernel x y (stressNetwork.site (localPerm k i))
    (stressNetwork.site ((sewingOfRow k).val (localPerm k i)))
    (colorPerm k u (localPerm k i)) (colorPerm k u (stressNetwork.loop (localPerm k i))) = _
  simp only [matching_transport,site_transport,loop_transport,color_transport]

def sewingWeight (x:Fin N→ℝ) (y:Fin 4→Spinor) (m:Sewing 8):ℂ:=
  ∑ u:Coloring N 8,if validColors stressNetwork m u then topologicalGraph x stressNetwork y m u else 0

theorem sewing_weight_transport (x:Fin N→ℝ) (y:Fin 4→Spinor) (k:Fin 60):
    sewingWeight x y (sewingOfRow k)=sewingWeight x y (canonicalSewing (shape k)):=by
  unfold sewingWeight
  rw [←Equiv.sum_comp (colorPerm k)]
  apply sum_congr rfl
  intro u _
  change (if validColors stressNetwork (sewingOfRow k) (colorPerm k u) then
    topologicalGraph x stressNetwork y (sewingOfRow k) (colorPerm k u) else 0)=_
  rw [propext (valid_transport k u),graph_transport]

end AdS4CFT3.M2AllRankProtectedStressEightSlot
