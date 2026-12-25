import AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-! # The full classical dressed single-flavor algebra has N free generators

The independently verified physical residual-invariance test identifies
the actual holomorphic Cartan ring with the dressed effective symmetric
polynomial ring, not merely its graded character. The standard
fundamental theorem of symmetric polynomials now gives a true algebra
isomorphism from a polynomial algebra on N elementary symmetric
generators. These become precisely the determinant/minor type
elementary dressings in the actual Cartesian scalar flavor. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingleFlavorInvariantAlgebra
open MvPolynomial
open D4FluxActualEigenvalueDiagonalFactors (P)
open D4FluxActualDressedAlternantPieri (Polys w)
open D4FluxActualSchurQuotient (dress)
open D4FluxActualSingleFlavorDressingImage
open D4FluxActualSingleFlavorPhysicalSelection (OneFlavor ResidualInvariant selected_flavor_and_phase Slot)
def dressedSymmetric (N k:ℕ) (a:Fin 4):
    symmetricSubalgebra (Fin N) ℂ→ₐ[ℂ] Polys N:=
  (dress k a).comp (symmetricSubalgebra (Fin N) ℂ).val
def physicalRing (N k:ℕ) (a:Fin 4):Subalgebra ℂ (Polys N):=
  (dressedSymmetric N k a).range
theorem dressedSymmetric_injective (N k:ℕ) [NeZero k] (a:Fin 4):
    Function.Injective (dressedSymmetric N k a):=
  (dress_injective k a).comp Subtype.val_injective
theorem ring_physical_test {N k:ℕ} [NeZero k] (a:Fin 4) (p:Polys N):
    p∈physicalRing N k a ↔
      OneFlavor a p ∧ ResidualInvariant k p ∧
      (∀π:Equiv.Perm (Fin N),∀x:Slot N→ℂ,
        eval (x∘permuteSlots π) p=eval x p):=by
  constructor
  · rintro ⟨q,rfl⟩
    have E:= (selected_flavor_and_phase a _).mp (dress_in_lattice k a q.val)
    refine ⟨E.1,E.2,?_⟩
    intro π x
    have H:=((symmetry_of_dressed k a q.val).mp q.property) π
    exact (eval_rename ..).symm.trans (congrArg (eval x) H)
  · rintro ⟨hf,hr,hw⟩
    have H:InFlavorLattice k a p:=(selected_flavor_and_phase a p).mpr ⟨hf,hr⟩
    obtain ⟨q,rfl,_⟩:=(exact_image k a p).mp H
    have S:IsSymmetric q:=(symmetry_of_dressed k a q).mpr
      (fun π=>MvPolynomial.funext (fun x=>(eval_rename ..).trans (hw π x)))
    exact ⟨⟨q,S⟩,rfl⟩
/-- The actual polynomial algebra, with no relations among its N
    elementary dressed generators. -/
def generatorEquiv (N k:ℕ) [NeZero k] (a:Fin 4):
    P N≃ₐ[ℂ] physicalRing N k a:=
  (esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N)).trans
    (AlgEquiv.ofInjective (dressedSymmetric N k a) (dressedSymmetric_injective N k a))
def minorGenerator {N:ℕ} (k:ℕ) (a:Fin 4) (i:Fin N):Polys N:=
  ∑S∈(Finset.univ:Finset (Fin N)).powersetCard (i.val+1),∏j∈S,w k a j
theorem actual_generator_image (N k:ℕ) [NeZero k] (a:Fin 4) (i:Fin N):
    ((generatorEquiv N k a (X i)):Polys N)=minorGenerator k a i:=by
  change dress k a ((esymmAlgEquiv (Fin N) ℂ (Fintype.card_fin N) (X i)).val)=_
  rw [esymmAlgEquiv_apply,esymmAlgHom_apply,aeval_X]
  simp [minorGenerator,esymm,dress]
theorem unique_elementary_representation (N k:ℕ) [NeZero k] (a:Fin 4)
    (p:physicalRing N k a):
    ∃!q:P N,((generatorEquiv N k a q):Polys N)=p.val:=by
  refine ⟨(generatorEquiv N k a).symm p,by simp,?_⟩
  intro q e
  apply (generatorEquiv N k a).injective
  rw [AlgEquiv.apply_symm_apply]
  exact Subtype.ext e
end AdS4CFT3.D4FluxActualSingleFlavorInvariantAlgebra
#print axioms AdS4CFT3.D4FluxActualSingleFlavorInvariantAlgebra.ring_physical_test
#print axioms AdS4CFT3.D4FluxActualSingleFlavorInvariantAlgebra.generatorEquiv
