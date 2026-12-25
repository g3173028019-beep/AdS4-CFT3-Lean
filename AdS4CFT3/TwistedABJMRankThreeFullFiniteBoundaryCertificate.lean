import AdS4CFT3.TwistedABJMRankThreeFiveActiveExclusion
import AdS4CFT3.TwistedABJMRankThreeIsolatedBoundaryDistinct
import AdS4CFT3.TwistedABJMRankThreeIsolatedPolynomialExclusion
/-! # Full generic rank-three finite chiral boundary certificate
The repeated-root phase obstruction removes five-active genuine
limits; the connected Cartan obstruction removes six-active
limits, without assuming distinct limiting roots. The remaining
four-active isolated square is automatically Weyl-distinct and
has the exact finite exterior-ratio polynomial system. Therefore
genuine finite nonzero rank-three limits of regular distinct
original solutions have no matter singularity whenever the
actual isolated-square gcd certificates hold on all doublet
orientations. This does not require an independent assumption
excluding simultaneous Weyl/chiral boundary limits, but it does
not evaluate singular localization or prove absence of pure
Weyl boundaries in the matter-regular sector. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem actual_generic_rank_three_finite_singular_isolated_distinct
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (singular:∃i j,¬regularEdge (phaseFugacity θ) (ξ i) (η j)):
    (chiralActiveSet (phaseFugacity θ) ξ η).card=4∧Function.Injective ξ∧Function.Injective η:=by
  have C:=actual_generic_rank_three_finite_singularity_four_active P A Y x y ξ η nx nz HY NX NZ B W R hk hr T S singular
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have Rows:=true_finite_limit_rows k τ Y HY x y ξ η NX NZ S R
  obtain ⟨Q⟩:=generic_rank_three_actual_chiral_square P A nt Rows nx nz singular
  exact ⟨C,rank_three_four_active_distinct P nx Q C.le⟩

theorem actual_generic_rank_three_finite_matter_regular_of_gcd
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (G:∀l u:Bool,rankThreeSquareGcdCertificate k τ (orientDoublets (phaseFugacity θ) l u)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  by_contra! singular
  obtain ⟨_,X,Z⟩:=actual_generic_rank_three_finite_singular_isolated_distinct P A Y x y ξ η nx nz HY NX NZ B W R hk hr T S singular
  obtain ⟨i,j,H⟩:=singular
  exact H (rank_three_finite_distinct_boundary_excluded_by_gcd P A hk hr T G Y x y ξ η nx nz X Z HY NX NZ B R S i j)

#print axioms actual_generic_rank_three_finite_singular_isolated_distinct
#print axioms actual_generic_rank_three_finite_matter_regular_of_gcd
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
