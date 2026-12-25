import AdS4CFT3.TwistedABJMRankThreeMatchingExclusion
import AdS4CFT3.TwistedABJMFiniteMatchingBoundedResonance
import AdS4CFT3.TwistedABJMRankThreeIsolatedPolynomialExclusion
/-! # Rank-three finite-box exclusion for arbitrary topological fugacity
The two-square exterior-pair matching argument can use the
genuine finite-box resonance obstruction directly. At generic
principal angles with the independent bounded nonresonance
condition on the actual topological fugacity, there is no need
to assume τ has finite order. Under distinct limiting node
spectra the only possible finite matter-singular boundary is an
isolated four-active square; the degree-k true exterior branch
and the exact polynomial gcd tests then decide its exclusion.
Repeated-root and simultaneous Weyl/matter limits remain separate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Filter

theorem actual_square_exterior_pair_regular_of_box
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:Fin 3→ℂ}
    {k:ℕ}{τ:ℂ}(NR:¬boundedDegreeResonance Y τ k 3)
    (nx:∀i,ξ i≠0)(Q:ActualFourFlavorSquare Y ξ η)
    {e f:Fin 3}(E:(univ\{Q.L.x,Q.L.y}:Finset (Fin 3))={e})
    (F:(univ\{Q.L.u,Q.L.v}:Finset (Fin 3))={f})
    (det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k):
    regularEdge Y (ξ e) (η f):=by
  have D:(∏i:Fin 3,ξ i)^k=τ^(Fintype.card (Fin 3))*(∏j:Fin 3,η j)^k:=by simpa using det
  have NR':¬boundedDegreeResonance Y τ k (Fintype.card (Fin 3)):=by simpa using NR
  constructor
  · intro N
    obtain ⟨σ,A,B,C⟩:=rank_three_matching_permutation E F Q.L.lowerDistinct Q.L.upperDistinct
    obtain ⟨i,H⟩:=finite_box_forbids_full_singular_matching ny NR' nx σ D
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
    · rw [A] at H;exact H.1 Q.edgeA
    · rw [B] at H;exact H.1 Q.edgeC
    · rw [C] at H;exact H.1 N
  · intro P
    have F':(univ\{Q.L.v,Q.L.u}:Finset (Fin 3))={f}:=by rw [pair_comm];exact F
    obtain ⟨σ,A,B,C⟩:=rank_three_matching_permutation E F' Q.L.lowerDistinct Q.L.upperDistinct.symm
    obtain ⟨i,H⟩:=finite_box_forbids_full_singular_matching ny NR' nx σ D
    rcases rank_three_pair_complement_cases E i with rfl|rfl|rfl
    · rw [A] at H;exact H.2 Q.edgeD
    · rw [B] at H;exact H.2 Q.edgeB
    · rw [C] at H;exact H.2 P

theorem generic_principal_rank_three_box_distinct_collision_isolated
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {ξ η:Fin 3→ℂ}{k:ℕ}{τ:ℂ}(nt:τ≠0)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k 3)
    (Rows:LimitRows (Y:=phaseFugacity θ) ξ η k τ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (X:Function.Injective ξ)(Z:Function.Injective η)
    (det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k)
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    (chiralActiveSet (phaseFugacity θ) ξ η).card=4:=by
  rcases generic_rank_three_distinct_active_count P A nt Rows nx nz X Z singular with H|H
  · exact H
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  obtain ⟨e,E⟩:=rank_three_pair_complement_singleton Q.L.lowerDistinct
  obtain ⟨f,F⟩:=rank_three_pair_complement_singleton Q.L.upperDistinct
  exact False.elim (all_active_rank_three_distinct_exterior_pair_singular P A nt Rows nx nz X Q E F H
    (actual_square_exterior_pair_regular_of_box (phaseFugacity_nonzero θ) NR nx Q E F det))

variable {ι:Type*}{F:Filter ι}[NeBot F]
theorem rank_three_finite_box_distinct_boundary_excluded_by_gcd
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)
    (NR:¬boundedDegreeResonance (phaseFugacity θ) τ k 3)
    (G:∀l u:Bool,rankThreeSquareGcdCertificate k τ (orientDoublets (phaseFugacity θ) l u))
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)(X:Function.Injective ξ)(Z:Function.Injective η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k:=by
    simpa using true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  by_contra! singular
  have C:=generic_principal_rank_three_box_distinct_collision_isolated P A nt NR Rows nx nz X Z det singular
  rcases generic_principal_rank_three_regular_collision_dichotomy P A hk τ nt Y x y ξ η nx nz HY NX NZ B R S singular with H|H
  · omega
  obtain ⟨l,u,r,Tr,z,Ad,E1,E2⟩:=H
  have Rr:=(rank_three_ratioBranches_mem hk nt (orientDoublets_nonzero (phaseFugacity_nonzero θ) l u) r).mp Tr
  exact rank_three_square_gcd_excludes_physical_reduced_roots nt
    (orientDoublets_nonzero (phaseFugacity_nonzero θ) l u) (G l u) Ad Rr E1 E2

#print axioms generic_principal_rank_three_box_distinct_collision_isolated
#print axioms rank_three_finite_box_distinct_boundary_excluded_by_gcd
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
