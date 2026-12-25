import AdS4CFT3.TwistedABJMRankThreeLevelOneOpenIndexContinuity
import AdS4CFT3.TwistedABJMGenericPrincipalDensity
/-! # Nonempty actual generic principal region with complete finite-chiral exclusion
The joint-polynomial sample neighborhood contains genuine
integer-independent principal chemical points by Baire density.
On those points, k=τ=1 physical radial nonresonance and the
complete finite rank-three chiral boundary exclusion hold.
The generic points form a dense subset of this principal open
neighborhood, not an assertion that integer independence itself
is open. At each such point the full original g≥2 signed active
index is continuous conditional only on the exact independent
pure-Weyl nonzero-determinant exclusion. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Set

theorem rank_three_level_one_nonempty_generic_chiral_free_region:
    ∃U:Set PrincipalAnglePoint,IsOpen U∧
      (∃θ∈U,integerIndependent θ.val)∧
      ∀θ∈U,integerIndependent θ.val→PrincipalFiniteChiralExcluded 3 1 1 θ.val:=by
  obtain ⟨ε,ep,H⟩:=Metric.eventually_nhds_iff.mp rational_square_neighborhood_finite_chirals_excluded
  let U:Set PrincipalAnglePoint:=Subtype.val ⁻¹' Metric.ball rationalSquareAngles ε
  have O:IsOpen U:=Metric.isOpen_ball.preimage continuous_subtype_val
  obtain ⟨θ,M,P,A⟩:=every_principal_angle_neighborhood_has_independent_point rational_square_angles_principal
    Metric.isOpen_ball (Metric.mem_ball_self ep)
  let θ':PrincipalAnglePoint:=⟨θ,P⟩
  have near:θ'∈U:=M
  refine ⟨U,O,⟨θ',near,A⟩,?_⟩
  intro p u I
  exact H (Metric.mem_ball.mp u) p.property I

theorem rank_three_level_one_generic_region_signed_index_continuity:
    ∃U:Set PrincipalAnglePoint,IsOpen U∧
      (∃θ∈U,integerIndependent θ.val)∧
      ∀θ∈U,integerIndependent θ.val→
        pureWeylBoundaryExcludedAtRank 3 1 1 (phaseFugacity θ.val)→
        ∀g:ℕ,2≤g→∀(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))),
          ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
            (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
            (principalHalfFugacity p.val)) θ:=by
  obtain ⟨U,O,N,H⟩:=rank_three_level_one_nonempty_generic_chiral_free_region
  refine ⟨U,O,N,?_⟩
  intro θ mem I No g hg n Bn
  have NR:=generic_principal_finite_order_box_nonresonance θ.property I
    (k:=1) (r:=1) (τ:=1) (by decide) (by decide) (by simp) 3
  exact original_active_principal_general_continuous g hg n Bn (by decide) (by decide)
    one_ne_zero θ NR (H θ mem I) No

#print axioms rank_three_level_one_nonempty_generic_chiral_free_region
#print axioms rank_three_level_one_generic_region_signed_index_continuity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
