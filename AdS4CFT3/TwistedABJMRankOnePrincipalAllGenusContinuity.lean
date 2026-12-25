import AdS4CFT3.TwistedABJMRankOneStrictBoundaryFixture
import AdS4CFT3.TwistedABJMExactBoundaryCertificatesFullIndex
import AdS4CFT3.TwistedABJMGenericFiniteOrderNonresonance
/-! # Unconditional-in-boundary-hypotheses principal rank-one all-genus continuity

At every integer-independent positive principal point,
every positive Chern-Simons level and finite-order
topological fugacity, the complete finite regular
active rank-one signed index is continuous at every
genus and integral balanced twist. No separate
pure-Weyl, Qdet or finite-chiral exclusion premise
remains. The actual active orbit count is locally
constant there as well.

The proof joins the independently derived abelian
strict-boundary and finite-chiral exclusion to the
generic finite-order radial nonescape and the true
full original all-genus signed-sum theorem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem rank_one_principal_all_genus_original_index_continuous
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (θ:PrincipalAnglePoint)(I:integerIndependent θ.val):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 1 k τ
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  exact strict_general_original_active_sum_continuous g n Bn (by decide) hk nt θ
    (generic_principal_finite_order_box_nonresonance θ.property I hk hr T 1)
    (principal_rank_one_finite_chiral_excluded θ.property k nt)
    (rank_one_strict_boundary_excluded hk (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property))

theorem rank_one_principal_active_orbit_card_locally_constant
    {k r:ℕ}(hk:0<k)(hr:0<r){τ:ℂ}(T:τ^r=1)
    (θ:PrincipalAnglePoint)(I:integerIndependent θ.val):
    ∀ᶠp in 𝓝 θ,(principalActiveFinset 1 k τ p).card=(principalActiveFinset 1 k τ θ).card:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow hr.ne'] at T;exact zero_ne_one T
  exact strict_general_active_card_locally_constant (by decide) hk nt θ
    (generic_principal_finite_order_box_nonresonance θ.property I hk hr T 1)
    (principal_rank_one_finite_chiral_excluded θ.property k nt)
    (rank_one_strict_boundary_excluded hk (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property))

#print axioms rank_one_principal_all_genus_original_index_continuous
#print axioms rank_one_principal_active_orbit_card_locally_constant
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
