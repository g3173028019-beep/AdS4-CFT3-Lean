import AdS4CFT3.TwistedABJMRankThreeFiveActiveDegeneracy
import AdS4CFT3.TwistedABJMFiniteBalancedComponentsResonance
import AdS4CFT3.TwistedABJMGenericFiniteOrderNonresonance
/-! # All six chiral-active rank-three vertices form one true divisor component
No limiting Weyl-distinctness hypothesis is needed. A genuine
generic-principal finite singular boundary has a four-flavor
square. If both remaining vertices are active, each has one
numerator and one denominator edge. These cannot both be the
mutual exterior pair by principal zero/pole separation,
so each exterior vertex is attached to the old square.
The true divisor graph is consequently connected across the
entire two spectra. The general balanced-component Cartan
resonance then excludes this branch on the finite-box safe
domain, including generic finite-order topological fugacity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem rank_three_all_active_graph_connected
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j))
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=6):
    ∀v w:Fin 3⊕Fin 3,component (phaseFugacity θ) ξ η v=component (phaseFugacity θ) ξ η w:=by
  let Y:=phaseFugacity θ
  have ny:∀a,Y a≠0:=phaseFugacity_nonzero θ
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt R nx nz singular
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton Q.L.lowerDistinct
  obtain ⟨f,F⟩:=rank_three_pair_complement_singleton Q.L.upperDistinct
  let root:=component Y ξ η (.inl Q.L.x)
  have linked(i j:Fin 3)(H:¬regularEdge Y (ξ i) (η j)):
      component Y ξ η (.inl i)=component Y ξ η (.inr j):=
    singular_pairs_same_component ((all_actual_divisors Y ny _ _).mp H)
  have U:component Y ξ η (.inr Q.L.u)=root:=
    (linked _ _ (fun H=>H.1 Q.edgeA)).symm
  have V:component Y ξ η (.inl Q.L.y)=root:=
    (linked _ _ (fun H=>H.2 Q.edgeB)).trans U
  have W:component Y ξ η (.inr Q.L.v)=root:=
    (linked _ _ (fun H=>H.2 Q.edgeD)).symm
  have All:chiralActiveSet Y ξ η=univ:=eq_of_subset_of_card_le (subset_univ _) (by
    change (chiralActiveSet Y ξ η).card=6 at C
    rw [card_univ,Fintype.card_sum,Fintype.card_fin,C])
  have xe:activeChiralVertex Y ξ η (.inl e):=mem_chiralActiveSet.mp (by rw [All];simp)
  have yf:activeChiralVertex Y ξ η (.inr f):=mem_chiralActiveSet.mp (by rw [All];simp)
  obtain ⟨⟨j,N⟩,⟨h,D⟩⟩:=active_lower_row_zero_and_pole R ny nt nx nz xe
  have ne:j≠h:=fun E=>principal_zero_pole_separation P (nx e) ⟨N,E.symm ▸ D⟩
  have L:component Y ξ η (.inl e)=root:=by
    rcases rank_three_pair_complement_cases F j with rfl|rfl|rfl
    · exact (linked _ _ (fun H=>H.1 N)).trans U
    · exact (linked _ _ (fun H=>H.1 N)).trans W
    · rcases rank_three_pair_complement_cases F h with rfl|rfl|rfl
      · exact (linked _ _ (fun H=>H.2 D)).trans U
      · exact (linked _ _ (fun H=>H.2 D)).trans W
      · exact False.elim (ne rfl)
  obtain ⟨⟨i,Nf⟩,⟨h,Df⟩⟩:=active_upper_row_zero_and_pole R ny nt nx nz yf
  have G:component Y ξ η (.inr f)=root:=by
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
    · exact (linked _ f (fun H=>H.1 Nf)).symm
    · exact (linked _ f (fun H=>H.1 Nf)).symm.trans V
    · exact (linked _ f (fun H=>H.1 Nf)).symm.trans L
  have Each(v:Fin 3⊕Fin 3):component Y ξ η v=root:=by
    rcases v with i|j
    · rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
      · rfl
      · exact V
      · exact L
    · rcases rank_three_pair_complement_cases F j with rfl|rfl|rfl
      · exact U
      · exact W
      · exact G
  exact fun v w=>(Each v).trans (Each w).symm

theorem generic_rank_three_all_active_impossible
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (R:LimitRows (Y:=phaseFugacity θ) ξ η k τ)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j))
    (C:(chiralActiveSet (phaseFugacity θ) ξ η).card=6):False:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have NR:¬boundedDegreeResonance (phaseFugacity θ) τ k (Fintype.card (Fin 3)):=by
    exact generic_principal_finite_order_box_nonresonance P A hk hr T _
  have D:(∏i:Fin 3,ξ i)^k=τ^(Fintype.card (Fin 3))*(∏j:Fin 3,η j)^k:=by simpa using det
  exact finite_nonresonance_excludes_connected_full_collision (phaseFugacity_nonzero θ) NR ξ η nx nz D
    (rank_three_all_active_graph_connected P A nt R nx nz singular C)

#print axioms rank_three_all_active_graph_connected
#print axioms generic_rank_three_all_active_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
