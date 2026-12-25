import AdS4CFT3.D4FluxActualTraceKernelPresentation
import Mathlib.RingTheory.Polynomial.Basic

/-! # Exact elimination to the finite mixed-trace presentation

Retain only the already proved finite family of positive allowed
row traces of total weight ≤kN. Every larger row trace is expressible
in these by the explicit collision reduction theorem; choose such an
expression, keeping retained variables unchanged. This makes a true
retraction from the infinite universal trace algebra to the finite
trace-symbol polynomial ring and intertwines actual evaluation.
Consequently the exact finite-generator relation ideal is the image
of the complete universal collision ideal. There are no lost
relations in eliminating the infinitely many unused generators.
The resulting presentation is a genuine algebra quotient over ℂ,
not a mere upper bound on generator count. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFiniteTracePresentation
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualMultiflavorResidualRing (weight trace physicalRing)
open D4FluxActualMultiflavorGeneratorCount (PositiveGenerator positive_generation)
open D4FluxActualUniversalTraceCollisionRelations
open D4FluxActualTraceKernelPresentation (exact_kernel)
abbrev Small (N k:ℕ):=MvPolynomial (PositiveGenerator N k) ℂ
variable (N k:ℕ) [NeZero k]
def letter (r:PositiveGenerator N k):Letter k:=⟨r.val,r.property.1,r.property.2.2⟩
def smallTraceMap:Small N k→ₐ[ℂ]Polys N:=aeval (fun r:PositiveGenerator N k=>trace r.val)
theorem small_range:(smallTraceMap N k).range=physicalRing N k:=by
  rw [smallTraceMap,aeval_range,positive_generation]
theorem can_eliminate (r:Letter k):∃F:Small N k,smallTraceMap N k F=trace r.val:=by
  have H:trace r.val∈physicalRing N k:=
    D4FluxActualMultiflavorResidualRing.trace_physical r.val r.property.1
  rw [←small_range N k] at H
  exact H
def replacement (r:Letter k):Small N k:=
  if H:weight r.val≤k*N then X (⟨r.val,r.property.1,H,r.property.2⟩:PositiveGenerator N k)
  else Classical.choose (can_eliminate N k r)
theorem replacement_actual (r:Letter k):smallTraceMap N k (replacement N k r)=trace r.val:=by
  by_cases H:weight r.val≤k*N
  · rw [replacement,dif_pos H]
    exact aeval_X _ _
  · rw [replacement,dif_neg H]
    exact Classical.choose_spec (can_eliminate N k r)
theorem replacement_small (r:PositiveGenerator N k):
    replacement N k (letter N k r)=X r:=by
  have H:weight (letter N k r).val≤k*N:=r.property.2.1
  rw [replacement,dif_pos H]
  congr 1
def eliminate:Formal k→ₐ[ℂ]Small N k:=aeval (replacement N k)
def includeSmall:Small N k→ₐ[ℂ]Formal k:=rename (letter N k)
theorem eliminate_include:(eliminate N k).comp (includeSmall N k)=AlgHom.id ℂ (Small N k):=by
  apply MvPolynomial.algHom_ext
  intro r
  change eliminate N k (rename (letter N k) (X r))=X r
  rw [rename_X]
  exact (aeval_X _ _).trans (replacement_small N k r)
theorem actual_factor:(smallTraceMap N k).comp (eliminate N k)=traceMap N k:=by
  apply MvPolynomial.algHom_ext
  intro r
  change smallTraceMap N k (eliminate N k (X r))=traceMap N k (X r)
  rw [eliminate,aeval_X,traceMap,aeval_X,replacement_actual]
def reducedIdeal:Ideal (Small N k):=Ideal.map (eliminate N k).toRingHom (collisionIdeal N k)
theorem finite_relation_ideal:
    RingHom.ker (smallTraceMap N k).toRingHom=reducedIdeal N k:=by
  apply le_antisymm
  · intro F hF
    have E:eliminate N k (includeSmall N k F)=F:=
      DFunLike.congr_fun (eliminate_include N k) F
    have G:includeSmall N k F∈collisionIdeal N k:=by
      rw [←exact_kernel,RingHom.mem_ker]
      change traceMap N k (includeSmall N k F)=0
      rw [←actual_factor]
      change smallTraceMap N k (eliminate N k (includeSmall N k F))=0
      rw [E]
      exact RingHom.mem_ker.mp hF
    have H:=Ideal.mem_map_of_mem (eliminate N k).toRingHom G
    change eliminate N k (includeSmall N k F)∈reducedIdeal N k at H
    rwa [E] at H
  · rw [reducedIdeal,Ideal.map_le_iff_le_comap]
    intro F hF
    change eliminate N k F∈RingHom.ker (smallTraceMap N k).toRingHom
    rw [RingHom.mem_ker]
    change smallTraceMap N k (eliminate N k F)=0
    have H:=DFunLike.congr_fun (actual_factor N k) F
    change smallTraceMap N k (eliminate N k F)=traceMap N k F at H
    rw [H]
    exact RingHom.mem_ker.mp (collisionIdeal_le_kernel N k hF)
theorem reduced_collision_generators:
    reducedIdeal N k=Ideal.span (Set.range (fun v:Fin (N+1)→Letter k=>
      eliminate N k (distinctFormal (N+1) v))):=by
  rw [reducedIdeal,collisionIdeal,Ideal.map_span]
  congr 1
  ext F
  constructor
  · rintro ⟨g,⟨v,rfl⟩,rfl⟩;exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩;exact ⟨distinctFormal (N+1) v,⟨v,rfl⟩,rfl⟩
def finitePresentation:(Small N k ⧸ reducedIdeal N k)≃ₐ[ℂ]physicalRing N k:=
  (Ideal.quotientEquivAlgOfEq ℂ (finite_relation_ideal N k).symm).trans
    ((Ideal.quotientKerEquivRange (smallTraceMap N k)).trans
      (Subalgebra.equivOfEq _ _ (small_range N k)))
end AdS4CFT3.D4FluxActualFiniteTracePresentation
#print axioms AdS4CFT3.D4FluxActualFiniteTracePresentation.finite_relation_ideal
#print axioms AdS4CFT3.D4FluxActualFiniteTracePresentation.finitePresentation
