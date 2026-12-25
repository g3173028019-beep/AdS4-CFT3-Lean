import AdS4CFT3.TwistedABJMRankThreeFullFiniteBoundaryCertificate
import AdS4CFT3.TwistedABJMPrincipalGeneralIndexContinuity
/-! # Genuine rank-three full signed active-index continuity certificate
At a generic physical principal chemical point and a positive
level with finite-order topological fugacity, the actual radial
nonescape condition follows from degree rigidity. The full
finite chiral boundary (including simultaneous Weyl/matter
degeneration) is excluded by the finite isolated-square gcd
tests in all actual orientations. With the remaining explicit
pure-Weyl nonzero-determinant exclusion, the universal physical
compactness and finite signed-sum theorem then yield continuity
of the complete original regular active index at every g≥2,
for arbitrary balanced integer flux. This is a conditional
finite-rank exact signed-sum theorem, not an evaluation of
the singular index or an asymptotic dominance result. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset

theorem rank_three_principal_finite_chiral_excluded_of_gcd
    {θ₀:Angles}(P:principalAngles θ₀)(A:integerIndependent θ₀)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (G:∀l u:Bool,rankThreeSquareGcdCertificate k τ (orientDoublets (phaseFugacity θ₀) l u)):
    PrincipalFiniteChiralExcluded 3 k τ θ₀:=by
  intro θ x y ξ η nx nz HP Hθ NX NZ W R S
  exact actual_generic_rank_three_finite_matter_regular_of_gcd P A (phaseFugacity∘θ) x y ξ η nx nz
    (phase_fugacity_continuous.continuousAt.tendsto.comp Hθ) NX NZ
    (.of_forall (fun m=>⟨phaseFugacity_balanced (HP m),phaseFugacity_nonzero (θ m)⟩))
    (.of_forall W) (.of_forall R) hk hr T (.of_forall S) G

theorem original_active_principal_rank_three_continuous_of_certificates
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (θ₀:PrincipalAnglePoint)(A:integerIndependent θ₀.val)
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (G:∀l u:Bool,rankThreeSquareGcdCertificate k τ (orientDoublets (phaseFugacity θ₀.val) l u))
    (No:pureWeylBoundaryExcludedAtRank 3 k τ (phaseFugacity θ₀.val)):
    ContinuousAt (fun θ:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val)) θ₀:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow (Nat.ne_of_gt hr)] at T;exact zero_ne_one T
  have NR:=generic_principal_finite_order_box_nonresonance θ₀.property A hk hr T 3
  exact original_active_principal_general_continuous g hg n Bn (by decide) hk nt θ₀ NR
    (rank_three_principal_finite_chiral_excluded_of_gcd θ₀.property A hk hr T G) No

#print axioms rank_three_principal_finite_chiral_excluded_of_gcd
#print axioms original_active_principal_rank_three_continuous_of_certificates
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
