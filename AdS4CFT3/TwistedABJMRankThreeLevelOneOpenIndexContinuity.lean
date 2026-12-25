import AdS4CFT3.TwistedABJMRankThreeLevelOneSampleOpenExclusion
import AdS4CFT3.TwistedABJMRankThreeFullBoundaryNoReducedRoots
/-! # Open-neighborhood finite-chiral exclusion and conditional full index continuity
Near the exact rational principal fixture, the universally
polynomial isolated-square pair has no common algebraic root in
either inequivalent orientation. At any generic positive
principal point in this neighborhood, finite-order τ=1 and k=1
give the true radial nonresonance condition; the complete
rank-three finite chiral classification then excludes every
finite matter singularity of genuine original moving vacua.
Consequently only the independent pure-Weyl nonzero-det
condition remains for continuity of the entire original
signed active index at genus at least two. This does not
claim that the latter condition is automatic, or continuity
at the rational resonant fixture itself. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem rational_square_neighborhood_finite_chirals_excluded:
    ∀ᶠθ in 𝓝 rationalSquareAngles,principalAngles θ→integerIndependent θ→
      PrincipalFiniteChiralExcluded 3 1 1 θ:=by
  filter_upwards [rational_principal_open_no_reduced_square] with θ H
  intro P A
  exact rank_three_principal_finite_chiral_excluded_of_no_reduced_roots P A
    (k:=1) (r:=1) (τ:=1) (by decide) (by decide) (by simp) (H P A)

theorem rational_square_neighborhood_full_index_continuity (g:ℕ)(hg:2≤g)
    (n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ∀ᶠθ in 𝓝 rationalSquareAngles,∀P:principalAngles θ,integerIndependent θ→
      pureWeylBoundaryExcludedAtRank 3 1 1 (phaseFugacity θ)→
      ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
        (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
        (principalHalfFugacity p.val)) ⟨θ,P⟩:=by
  filter_upwards [rational_square_neighborhood_finite_chirals_excluded] with θ H
  intro P A No
  have NR:=generic_principal_finite_order_box_nonresonance P A
    (k:=1) (r:=1) (τ:=1) (by decide) (by decide) (by simp) 3
  exact original_active_principal_general_continuous g hg n Bn (by decide) (by decide) one_ne_zero
    ⟨θ,P⟩ NR (H P A) No

#print axioms rational_square_neighborhood_finite_chirals_excluded
#print axioms rational_square_neighborhood_full_index_continuity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
