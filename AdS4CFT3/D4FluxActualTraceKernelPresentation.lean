import AdS4CFT3.D4FluxActualTraceNormalFormIndependence
import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Full classical four-flavor finite-rank trace relation ideal

For the genuine residual Cartan invariant ring the ideal of *all*
relations among the positive allowed mixed row traces is generated
by the universal (N+1)-row collision identities. The previous
normal form shows that arbitrary universal trace polynomials
reduce modulo these relations to trace number ≤N. The actual
leading occupied-row proof shows these representatives have
injective trace image. No extra formal relations are possible.
The actual trace map is also surjective onto the already proved
physical invariant algebra. Thus the resulting quotient
presentation is exact for every level and finite rank, with
explicit formulas for its universal generators and relations.
This does not assume or prove interacting quantum monopole OPE.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTraceKernelPresentation
open MvPolynomial
open D4FluxActualUniversalTraceCollisionRelations
open D4FluxActualTraceCollisionNormalForm (actual_normal_form)
open D4FluxActualTraceNormalFormIndependence (low_degree_nonzero)
open D4FluxActualMultiflavorResidualRing (physicalRing trace trace_physical)
open D4FluxActualMultiflavorGeneratorCount (positive_generation)
theorem exact_kernel (N k:ℕ):
    RingHom.ker (traceMap N k).toRingHom=collisionIdeal N k:=by
  apply le_antisymm
  · intro F hF
    obtain ⟨G,hd,hI⟩:=actual_normal_form N k F
    have hG:traceMap N k G=0:=by
      have Z:=RingHom.mem_ker.mp (collisionIdeal_le_kernel N k hI)
      have E:=RingHom.mem_ker.mp hF
      change traceMap N k (F-G)=0 at Z
      change traceMap N k F=0 at E
      simpa [E] using Z
    have E:G=0:=by
      by_contra Z
      exact low_degree_nonzero G hd Z hG
    simpa [E] using hI
  · exact collisionIdeal_le_kernel N k
theorem exact_range (N k:ℕ) [NeZero k]:
    (traceMap N k).range=physicalRing N k:=by
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    change traceMap N k F∈physicalRing N k
    induction F using MvPolynomial.induction_on with
    | C a=>
      rw [show traceMap N k (C a)=algebraMap ℂ _ a from (traceMap N k).commutes a]
      exact (physicalRing N k).algebraMap_mem a
    | add F G hF hG=>
      rw [map_add]
      exact (physicalRing N k).add_mem hF hG
    | mul_X F r hF=>
      rw [map_mul,show traceMap N k (X r)=trace r.val from aeval_X _ _]
      exact (physicalRing N k).mul_mem hF (trace_physical r.val r.property.1)
  · rw [positive_generation N k]
    apply Algebra.adjoin_le
    rintro f ⟨r,rfl⟩
    let l:Letter k:=⟨r.val,r.property.1,r.property.2.2⟩
    exact ⟨X l,aeval_X _ _⟩
theorem actual_relation_iff (N k:ℕ) (F G:Formal k):
    traceMap N k F=traceMap N k G ↔ F-G∈collisionIdeal N k:=by
  rw [←exact_kernel, RingHom.mem_ker]
  change _↔traceMap N k (F-G)=0
  rw [map_sub,sub_eq_zero]
def presentation (N k:ℕ) [NeZero k]:
    (Formal k ⧸ collisionIdeal N k) ≃ₐ[ℂ] physicalRing N k:=
  (Ideal.quotientEquivAlgOfEq ℂ (exact_kernel N k).symm).trans
    ((Ideal.quotientKerEquivRange (traceMap N k)).trans
      (Subalgebra.equivOfEq _ _ (exact_range N k)))
end AdS4CFT3.D4FluxActualTraceKernelPresentation
#print axioms AdS4CFT3.D4FluxActualTraceKernelPresentation.exact_kernel
#print axioms AdS4CFT3.D4FluxActualTraceKernelPresentation.presentation
