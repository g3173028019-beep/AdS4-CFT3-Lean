import AdS4CFT3.TwistedABJMSymmetricPointCollisionNeighborhood
import AdS4CFT3.TwistedABJMPrincipalNonresonantPerturbation
/-! # Nonempty physical open region of genuine rank-two index continuity
The exact equal-angle collision-polynomial fixture gives a
principal neighborhood in which *every* matter-regular
quotient zero is Weyl-distinct. Although the central equal-angle
point is finite-box resonant, the independent verified principal
nonresonance perturbation finds nearby safe points, and the
finite resonance complement is open. Their intersection is a
nonempty open region of the genuine principal parameter space.
On this actual open region the full signed regular active
original genus≥2 localized index is continuous, with no extra
pure-Weyl hypothesis imposed. This does not cover the entire
principal chamber or the zero-weight singular localization. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

theorem principal_rank_two_level_one_nonempty_safe_region:
    ∃U:Set PrincipalAnglePoint,IsOpen U∧U.Nonempty∧
      ∀θ∈U,¬boundedDegreeResonance (phaseFugacity θ.val) 1 1 2∧
        pureWeylBoundaryExcluded 1 1 (phaseFugacity θ.val):=by
  obtain ⟨ε,ep,H⟩:=Metric.eventually_nhds_iff.mp matter_regular_Weyl_distinct_near_symmetric
  let V:Set Angles:={θ:Angles | ¬boundedDegreeResonance (phaseFugacity θ) 1 1 2}
  let U:Set PrincipalAnglePoint:=Metric.ball symmetricPrincipalAngle ε∩Subtype.val ⁻¹' V
  have O:IsOpen U:=Metric.isOpen_ball.inter ((finite_principal_nonresonance_open 1 2 1).preimage continuous_subtype_val)
  obtain ⟨θ,P,close,NR⟩:=every_principal_point_has_nearby_finite_nonresonance symmetricPrincipalAngle.property
    (by decide:0<1) 2 ep
  let θ':PrincipalAnglePoint:=⟨θ,P⟩
  have near:dist θ' symmetricPrincipalAngle<ε:=by
    change dist θ symmetricPrincipalAngle.val<ε
    rw [dist_eq_norm]
    exact close
  have M:θ'∈U:=⟨Metric.mem_ball.mpr near,NR⟩
  refine ⟨U,O,⟨θ',M⟩,?_⟩
  intro θ mem
  exact ⟨mem.2,fun z R Q _=>H (Metric.mem_ball.mp mem.1) z R Q⟩

theorem principal_rank_two_level_one_actual_open_index_continuity:
    ∃U:Set PrincipalAnglePoint,IsOpen U∧U.Nonempty∧
      ∀θ∈U,∀(g:ℕ),2≤g→∀(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))),
        ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 2 1 1
          (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=by
  obtain ⟨U,O,N,H⟩:=principal_rank_two_level_one_nonempty_safe_region
  refine ⟨U,O,N,?_⟩
  intro θ mem g hg n Bn
  exact original_active_principal_rank_two_continuous g hg n Bn (by decide) one_ne_zero θ (H θ mem).1 (H θ mem).2

#print axioms principal_rank_two_level_one_actual_open_index_continuity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
