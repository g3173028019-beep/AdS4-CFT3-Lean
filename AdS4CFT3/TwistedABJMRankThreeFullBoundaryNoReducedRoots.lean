import AdS4CFT3.TwistedABJMRankThreeFullFiniteBoundaryCertificate
import AdS4CFT3.TwistedABJMRankThreeSquareReducedRootCovariance
import AdS4CFT3.TwistedABJMPrincipalGeneralIndexContinuity
/-! # General full finite boundary exclusion from direct no-root statements
The generic rank-three physical finite singular-limit classification
and exact rational reduction reduce complete chiral boundary
absence to exclusion of physically admissible reduced roots,
not necessarily a particular gcd certificate. This form covers
the verified Gaussian Bezout poly witnesses and candidate open
regions where the jointly polynomial equations have no common
root. It joins the general signed active-index continuity theorem
without presupposing Weyl-distinctness of the limiting roots. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem actual_generic_rank_three_finite_matter_regular_of_no_reduced_roots
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    (Y:ι→Flavors)(x y:ι→Fin 3→ℂ)(ξ η:Fin 3→ℂ)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (HY:Tendsto Y F (𝓝 (phaseFugacity θ)))
    (NX:∀i,Tendsto (fun t=>x t i) F (𝓝 (ξ i)))(NZ:∀j,Tendsto (fun t=>y t j) F (𝓝 (η j)))
    (B:∀ᶠt in F,balanced (Y t)∧∀a,Y t a≠0)
    (W:∀ᶠt in F,Function.Injective (x t)∧Function.Injective (y t))
    (R:∀ᶠt in F,configurationRegular (Y t) (x t) (y t))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)(S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (No:∀l u:Bool,¬SquareReducedRoot k τ (orientDoublets (phaseFugacity θ) l u)):
    ∀i j,regularEdge (phaseFugacity θ) (ξ i) (η j):=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  by_contra! singular
  have C:=actual_generic_rank_three_finite_singularity_four_active P A Y x y ξ η nx nz HY NX NZ B W R hk hr T S singular
  rcases generic_principal_rank_three_regular_collision_dichotomy P A hk τ nt Y x y ξ η nx nz HY NX NZ B R S singular with H|H
  · omega
  obtain ⟨l,u,s,Hs,z,Ad,E1,E2⟩:=H
  have E:τ^3*((orientDoublets (phaseFugacity θ) l u) 0*(orientDoublets (phaseFugacity θ) l u) 1)^k*s^k=1:=
    (rank_three_ratioBranches_mem hk nt (orientDoublets_nonzero (phaseFugacity_nonzero θ) l u) s).mp Hs
  exact No l u ⟨z,s,Ad,E,E1,E2⟩

theorem rank_three_principal_finite_chiral_excluded_of_no_reduced_roots
    {θ₀:Angles}(P:principalAngles θ₀)(A:integerIndependent θ₀)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (No:∀l u:Bool,¬SquareReducedRoot k τ (orientDoublets (phaseFugacity θ₀) l u)):
    PrincipalFiniteChiralExcluded 3 k τ θ₀:=by
  intro θ x y ξ η nx nz HP Hθ NX NZ W R S
  exact actual_generic_rank_three_finite_matter_regular_of_no_reduced_roots P A (phaseFugacity∘θ) x y ξ η nx nz
    (phase_fugacity_continuous.continuousAt.tendsto.comp Hθ) NX NZ
    (.of_forall (fun m=>⟨phaseFugacity_balanced (HP m),phaseFugacity_nonzero (θ m)⟩))
    (.of_forall W) (.of_forall R) hk hr T (.of_forall S) No

theorem rank_three_principal_full_signed_active_continuous_of_no_reduced_roots
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (θ₀:PrincipalAnglePoint)(A:integerIndependent θ₀.val)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (No:∀l u:Bool,¬SquareReducedRoot k τ (orientDoublets (phaseFugacity θ₀.val) l u))
    (W:pureWeylBoundaryExcludedAtRank 3 k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have NR:=generic_principal_finite_order_box_nonresonance θ₀.property A hk hr T 3
  exact original_active_principal_general_continuous g hg n Bn (by decide) hk nt θ₀ NR
    (rank_three_principal_finite_chiral_excluded_of_no_reduced_roots θ₀.property A hk hr T No) W

#print axioms actual_generic_rank_three_finite_matter_regular_of_no_reduced_roots
#print axioms rank_three_principal_full_signed_active_continuous_of_no_reduced_roots
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
