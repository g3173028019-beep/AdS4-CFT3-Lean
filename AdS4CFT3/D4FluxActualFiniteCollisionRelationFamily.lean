import AdS4CFT3.D4FluxActualFiniteTracePresentation

/-! # A finite family selected from the exact collision relations

Since the retained physical trace alphabet is finite, the genuine
finite-symbol polynomial ring is Noetherian. Its exact relation
ideal therefore admits a finite generating subset *of the reduced
universal (N+1)-row collision relations themselves*, rather than
an unspecified set of unrelated formal constraints. This proves
a full finite presentation existence theorem and explicitly
identifies the allowed finite relation family. The theorem does not
assert a minimal cardinality or an efficient algorithm for
selecting that finite subset. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFiniteCollisionRelationFamily
open D4FluxActualUniversalTraceCollisionRelations
open D4FluxActualFiniteTracePresentation
open D4FluxActualMultiflavorResidualRing (physicalRing)
variable (N k:ℕ) [NeZero k]
def relation (v:Fin (N+1)→Letter k):Small N k:=
  eliminate N k (distinctFormal (N+1) v)
theorem finite_relation_family:
    ∃s:Finset (Small N k),↑s⊆Set.range (relation N k) ∧
      RingHom.ker (smallTraceMap N k).toRingHom=Ideal.span (↑s:Set (Small N k)):=by
  have H:(Ideal.span (Set.range (relation N k))).FG:=
    (Ideal.span _).fg_of_isNoetherianRing
  obtain ⟨s,hs,E⟩:=(Submodule.fg_span_iff_fg_span_finset_subset (R:=Small N k)
    (Set.range (relation N k))).mp H
  refine ⟨s,hs,?_⟩
  rw [finite_relation_ideal,reduced_collision_generators]
  exact E
theorem finite_presentation_from_collision:
    ∃s:Finset (Small N k),↑s⊆Set.range (relation N k) ∧
      Nonempty ((Small N k ⧸ Ideal.span (↑s:Set (Small N k))) ≃ₐ[ℂ] physicalRing N k):=by
  obtain ⟨s,hs,E⟩:=finite_relation_family N k
  refine ⟨s,hs,⟨?_⟩⟩
  exact (Ideal.quotientEquivAlgOfEq ℂ (E.symm.trans (finite_relation_ideal N k))).trans
    (finitePresentation N k)
end AdS4CFT3.D4FluxActualFiniteCollisionRelationFamily
#print axioms AdS4CFT3.D4FluxActualFiniteCollisionRelationFamily.finite_presentation_from_collision
