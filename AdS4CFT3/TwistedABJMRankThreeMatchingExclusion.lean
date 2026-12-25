import AdS4CFT3.TwistedABJMGenericSameChiralityMatching
import AdS4CFT3.TwistedABJMRankThreeExteriorPairSingular
import AdS4CFT3.TwistedABJMRankThreeDistinctBoundaryDichotomy
/-! # Full rank-three chiral overlap exclusion at finite-order topological fugacity
Any chiral square has two opposite numerator edges and two
opposite denominator edges. A singular remaining upper/lower
pair thus completes one of the two single-chirality perfect
matchings of the complete three-label gauge nodes, irrespective
of its flavor. The exact global Cartan product forbids either
matching at generic principal angles, positive level and any
finite-order topological fugacity. Consequently the previously
identified six-active Weyl-distinct boundary is impossible.
This uses the original determinant constraint, not a cancellation
assumption about the handle or the relative singular rates. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter

theorem rank_three_matching_permutation {i j h a b c:Fin 3}
    (I:(univ\{i,j}:Finset (Fin 3))={h})(J:(univ\{a,b}:Finset (Fin 3))={c})
    (ij:i≠j)(ab:a≠b):
    ∃σ:Equiv.Perm (Fin 3),σ i=a∧σ j=b∧σ h=c:=by
  have H:h∉({i,j}:Finset (Fin 3)):=by
    have Q:h∈(univ\{i,j}:Finset (Fin 3)):=by rw [I];simp
    exact (mem_sdiff.mp Q).2
  have hi:h≠i:=fun E=>H (by simp [E])
  have hj:h≠j:=fun E=>H (by simp [E])
  let f:Fin 3→Fin 3:=fun s=>if s=i then a else if s=j then b else c
  have A:f i=a:=by simp [f]
  have B:f j=b:=by simp [f,ij.symm]
  have C:f h=c:=by simp [f,hi,hj]
  have S:Function.Surjective f:=by
    intro w
    rcases rank_three_pair_complement_cases J w with rfl|rfl|rfl
    · exact ⟨i,A⟩
    · exact ⟨j,B⟩
    · exact ⟨h,C⟩
  let σ:=Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr S,S⟩
  exact ⟨σ,A,B,C⟩

theorem actual_square_exterior_pair_regular_of_cartan
    {Y:Flavors}(M:BalancedMonomialOnly Y){ξ η:Fin 3→ℂ}
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (nx:∀i,ξ i≠0)(Q:ActualFourFlavorSquare Y ξ η)
    {e f:Fin 3}(E:(univ\{Q.L.x,Q.L.y}:Finset (Fin 3))={e})
    (F:(univ\{Q.L.u,Q.L.v}:Finset (Fin 3))={f})
    (det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k):
    regularEdge Y (ξ e) (η f):=by
  have D:(∏i:Fin 3,ξ i)^k=τ^(Fintype.card (Fin 3))*(∏j:Fin 3,η j)^k:=by simpa using det
  constructor
  · intro N
    obtain ⟨σ,A,B,C⟩:=rank_three_matching_permutation E F Q.L.lowerDistinct Q.L.upperDistinct
    apply generic_numerator_matching_impossible M hk hr T nx σ D
    intro i
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
    · rw [A];exact Q.edgeA
    · rw [B];exact Q.edgeC
    · rw [C];exact N
  · intro P
    have F':(univ\{Q.L.v,Q.L.u}:Finset (Fin 3))={f}:=by rw [pair_comm];exact F
    obtain ⟨σ,A,B,C⟩:=rank_three_matching_permutation E F' Q.L.lowerDistinct Q.L.upperDistinct.symm
    apply generic_denominator_matching_impossible M hk hr T nx σ D
    intro i
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
    · rw [A];exact Q.edgeD
    · rw [B];exact Q.edgeB
    · rw [C];exact P

theorem generic_principal_rank_three_distinct_finite_collision_isolated
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (X:Function.Injective ξ)(Z:Function.Injective η)
    (det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    (chiralActiveSet (phaseFugacity θ) ξ η).card=4:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  rcases generic_rank_three_distinct_active_count P A nt Rows nx nz X Z singular with H|H
  · exact H
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton Q.L.lowerDistinct
  obtain ⟨f,F⟩:=rank_three_pair_complement_singleton Q.L.upperDistinct
  exact False.elim (all_active_rank_three_distinct_exterior_pair_singular P A nt Rows nx nz X Q E F H
    (actual_square_exterior_pair_regular_of_cartan (generic_principal_balanced_monomial_only P A)
      hk hr T nx Q E F det))

#print axioms actual_square_exterior_pair_regular_of_cartan
#print axioms generic_principal_rank_three_distinct_finite_collision_isolated
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
