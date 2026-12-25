import AdS4CFT3.TwistedABJMRankThreeSquarePolynomialCertificate
import AdS4CFT3.TwistedABJMRankThreeGenericRegularBranchDichotomy
import AdS4CFT3.TwistedABJMRankThreeMatchingExclusion
/-! # Rank-three true finite chiral boundary exclusion by square certificates
A gcd certificate for each within-doublet orientation rules out
all isolated square charts in the exact finite-rank limit.
At generic principal angles and finite-order topological phase,
every remaining matter-singular rank-three finite nonzero limit
must then have a repeated root at one of the gauge nodes.
With separately assumed limiting Weyl distinctness there is no
such finite chiral boundary. No claim is made here about repeated
roots, noncompact limits on a resonance, or index dominance. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem actual_isolated_rank_three_square_gcd_impossible
    (L:AlternatingSquareLabels 3){k:ℕ}{τ:ℂ}(nt:τ≠0)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ){θ:Angles}(P:principalAngles θ)
    (G:rankThreeSquareGcdCertificate k τ (phaseFugacity θ))
    (ξ η:Fin 3→ℂ)(H:L.IsolatedBoundary (phaseFugacity θ) ξ η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):False:=by
  obtain ⟨z,r,Ad,T,A,B⟩:=actual_rank_three_regular_ratio_constraints L k τ nt Y x y P ξ η H HY NX NZ B R S
  exact rank_three_square_gcd_excludes_physical_reduced_roots nt (phaseFugacity_nonzero θ) G Ad T A B

theorem rank_three_finite_distinct_boundary_excluded_by_gcd
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (G:∀l u:Bool,rankThreeSquareGcdCertificate k τ (orientDoublets (phaseFugacity θ) l u))
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)(X:Function.Injective ξ)(Z:Function.Injective η)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  have det:(∏i:Fin 3,ξ i)^k=τ^3*(∏j:Fin 3,η j)^k:=by
    simpa using true_finite_limit_cartan_det k τ Y x y ξ η NX NZ S
  by_contra! singular
  have C:=generic_principal_rank_three_distinct_finite_collision_isolated P A hk hr T Rows nx nz X Z det singular
  rcases generic_principal_rank_three_regular_collision_dichotomy P A hk τ nt Y x y ξ η nx nz HY NX NZ B R S singular with H|H
  · omega
  obtain ⟨l,u,r,Tr,z,Ad,E1,E2⟩:=H
  have Rr:=(rank_three_ratioBranches_mem hk nt (orientDoublets_nonzero (phaseFugacity_nonzero θ) l u) r).mp Tr
  exact rank_three_square_gcd_excludes_physical_reduced_roots nt
    (orientDoublets_nonzero (phaseFugacity_nonzero θ) l u) (G l u) Ad Rr E1 E2

#print axioms actual_isolated_rank_three_square_gcd_impossible
#print axioms rank_three_finite_distinct_boundary_excluded_by_gcd
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
