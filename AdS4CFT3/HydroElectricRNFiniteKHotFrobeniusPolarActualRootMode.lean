import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentFullQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundFullQNM
/-!
# Full original physical mode at a specified genuine polar root
Not only existence of some original source-free field:
for every actual positive or negative master Robin source
zero on the joint chart with nonzero boundary value, the
very same frequency and actual master normal mode reconstruct
into the complete original source-free EF Einstein–Maxwell
perturbation. This allows direct matching to matrix residues.
-/
noncomputable section
set_option maxHeartbeats 170000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

theorem actual_sound_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (P:shearPhysicalP F.a F.K s∈shearJointDomain F.a F.apos.le F.hot)
    (Z:soundRobinSource F.a F.K F.apos.le F.hot s=0)
    (N:soundRobinValue F.a F.K F.apos.le F.hot s≠0):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  obtain ⟨Y,D,B,V,R,A,G⟩:=actual_sound_analytic_partner F.apos F.hot F.Kpos P
  have S:s∈frobDisk F.a:=P.1.1
  have C:=actual_polar_fourth_from_analytic_tip F.apos.le F.hot F.Kpos
    (roots F.apos.le F.Kpos.le).1 S B (shear_match_pos F.hot) (shear_match_lt_one F.hot) A G
  have X:=zero_polar_fourth F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).2 S
  have R0:robin F.K (rootM F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have U:=actual_source_free_invariants F.apos.le F.Kpos B X.second.regular (R.trans Z) R0
    (Or.inl (V ▸ N))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C X
  exact ⟨_,_,_,_,continued_full_normalizable_EF F T U.2.2.2 U.2.1 U.2.2.1⟩

theorem actual_incoherent_root_full_mode (F:PhysicalFamily) {s:ℂ}
    (P:photonContinuedP F.a F.K s∈photonJointDomain F.a F.apos.le F.hot)
    (Z:incoherentRobinSource F.a F.K F.apos.le F.hot s=0)
    (N:incoherentRobinValue F.a F.K F.apos.le F.hot s≠0):
    ∃ψ ψd v vd:ℝ→ℂ,ContinuedNormalizableEF F s ψ ψd v vd:=by
  have S:s∈frobDisk F.a:=P.1.1.1
  have B:=actual_photon_partner_fourth F.apos F.hot F.Kpos P
  obtain ⟨V,R⟩:=actual_photon_partner_UV F.apos F.hot F.Kpos P
  have C:=zero_polar_fourth F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).1 S
  have R0:robin F.K (rootP F.a F.K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have U:=actual_source_free_invariants F.apos.le F.Kpos C.second.regular B.second.regular R0 (R.trans Z)
    (Or.inr (V ▸ N))
  have T:=actual_continued_invariant_fourth F.apos.le F.Kpos C B
  exact ⟨_,_,_,_,continued_full_normalizable_EF F T U.2.2.2 U.2.1 U.2.2.1⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
