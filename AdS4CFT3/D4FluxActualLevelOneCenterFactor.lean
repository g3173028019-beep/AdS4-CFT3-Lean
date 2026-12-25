import AdS4CFT3.D4FluxActualCenterRelativeCoordinates
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Exact classical level-one C⁴ singleton factor of the Cartan ring

The actual center-relative coordinate changes diagonalize the
Weyl action into a fixed four-coordinate center and the genuine
linear sum-zero relative action. Via the iterated multivariate
polynomial equivalence, every physical level-one invariant has
arbitrary center polynomial dependence with each coefficient
a genuine relative invariant. Conversely every polynomial in
the four center coordinates with relative invariant coefficients
gives an actual physical invariant. This proves an algebra
isomorphism, not just a Hilbert-series factorization. It isolates
the classical free center singleton from the interacting relative
algebra; the level-one physical quantum center decoupling is a
standard separate field-theoretic input. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualLevelOneCenterFactor
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (permuteSlots)
open D4FluxActualMultiflavorResidualRing (physicalRing physical_test WeylInvariant allowed)
open D4FluxActualCenterRelativeCoordinates
set_option backward.isDefEq.respectTransparency false
variable (N:ℕ)
def relativeValue (i:Fin (N+1)) (a:Fin 4):Rel N:=
  Fin.cases (-(∑j:Fin N,X (j,a))) (fun j=>X (j,a)) i
def relativeAction (π:Equiv.Perm (Fin (N+1))):Rel N→ₐ[ℂ]Rel N:=
  aeval (fun ja:Fin N×Fin 4=>relativeValue N (π ja.1.succ) ja.2)
def relativeRing:Subalgebra ℂ (Rel N) where
  carrier:={F|∀π:Equiv.Perm (Fin (N+1)),relativeAction N π F=F}
  algebraMap_mem' c:=by intro π;exact (relativeAction N π).commutes c
  add_mem' hf hg:=by intro π;rw [map_add,hf π,hg π]
  mul_mem' hf hg:=by intro π;rw [map_mul,hf π,hg π]
abbrev Nested:=MvPolynomial (Fin 4) (Rel N)
def nestedEquiv:Frame N≃ₐ[ℂ]Nested N:=sumAlgEquiv ℂ _ _
theorem nested_relative (i:Fin (N+1)) (a:Fin 4):
    nestedEquiv N (relValue N i a)=C (relativeValue N i a):=by
  cases i using Fin.cases with
  | zero=>
    change nestedEquiv N (-(∑j:Fin N,rX N j a))=C (-(∑j:Fin N,X (j,a)))
    rw [map_neg,map_sum,map_neg,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact sumAlgEquiv_X_inr ℂ _ _ (j,a)
  | succ j=>exact sumAlgEquiv_X_inr ℂ _ _ (j,a)
theorem nested_intertwine (π:Equiv.Perm (Fin (N+1))):
    (nestedEquiv N).toAlgHom.comp (frameAction N π)=
      (mapAlgHom (relativeAction N π)).comp (nestedEquiv N).toAlgHom:=by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl a=>
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    change nestedEquiv N (frameAction N π (cX N a))=mapAlgHom (relativeAction N π) (nestedEquiv N (X (Sum.inl a)))
    rw [frame_cX,show cX N a=X (Sum.inl a) from rfl,nestedEquiv,sumAlgEquiv_X_inl,mapAlgHom_apply,map_X]
  | inr ja=>
    rcases ja with ⟨j,a⟩
    rw [AlgHom.comp_apply,AlgHom.comp_apply]
    change nestedEquiv N (frameAction N π (rX N j a))=
      mapAlgHom (relativeAction N π) (nestedEquiv N (X (Sum.inr (j,a))))
    rw [frame_rX,nested_relative,nestedEquiv,sumAlgEquiv_X_inr,mapAlgHom_apply,map_C]
    congr 1
    exact (show relativeAction N π (X (j,a))=relativeValue N (π j.succ) a from aeval_X _ _).symm
def cartanNested:Polys (N+1)≃ₐ[ℂ]Nested N:=
  (centerRelativeEquiv N).trans (nestedEquiv N)
theorem cartan_intertwine (π:Equiv.Perm (Fin (N+1))) (F:Polys (N+1)):
    cartanNested N (rename (permuteSlots π) F)=
      map (relativeAction N π).toRingHom (cartanNested N F):=by
  have E:=DFunLike.congr_fun (frame_intertwines N π) F
  have T:=DFunLike.congr_fun (nested_intertwine N π) (toFrame N F)
  change toFrame N (rename (permuteSlots π) F)=frameAction N π (toFrame N F) at E
  change nestedEquiv N (frameAction N π (toFrame N F))=map (relativeAction N π).toRingHom (nestedEquiv N (toFrame N F)) at T
  change nestedEquiv N (toFrame N (rename (permuteSlots π) F))=_
  rw [E]
  exact T
theorem actual_center_coeff_iff (F:Polys (N+1)):
    F∈physicalRing (N+1) 1 ↔ ∀d:Fin 4→₀ℕ,(cartanNested N F).coeff d∈relativeRing N:=by
  have I:NeZero (1:ℕ):=inferInstance
  rw [physical_test]
  have A:∀d∈F.support,allowed 1 d:=by intro d hd i;exact one_dvd _
  constructor
  · intro H d π
    have E:=cartan_intertwine N π F
    rw [H.2 π] at E
    have G:=congrArg (fun p:Nested N=>p.coeff d) E
    rw [coeff_map] at G
    exact G.symm
  · intro H
    refine ⟨A,?_⟩
    intro π
    apply (cartanNested N).injective
    rw [cartan_intertwine]
    apply MvPolynomial.ext
    intro d
    rw [coeff_map]
    exact H d π
def includeCoeffs:MvPolynomial (Fin 4) (relativeRing N)→ₐ[ℂ]Nested N:=
  mapAlgHom (relativeRing N).val
theorem includeCoeffs_inj:Function.Injective (includeCoeffs N):=
  map_injective _ Subtype.val_injective
theorem actual_coeff_range (F:Nested N):
    F∈(includeCoeffs N).range ↔ ∀d:Fin 4→₀ℕ,F.coeff d∈relativeRing N:=by
  constructor
  · rintro ⟨G,rfl⟩ d
    change (map (relativeRing N).val.toRingHom G).coeff d∈relativeRing N
    rw [coeff_map]
    exact (G.coeff d).property
  · intro H
    let G:MvPolynomial (Fin 4) (relativeRing N):=∑d∈F.support,monomial d (⟨F.coeff d,H d⟩:relativeRing N)
    refine ⟨G,?_⟩
    change map (relativeRing N).val.toRingHom G=F
    dsimp only [G]
    rw [map_sum]
    simp_rw [map_monomial]
    exact F.support_sum_monomial_coeff
def actualCenterMap:MvPolynomial (Fin 4) (relativeRing N)→ₐ[ℂ]physicalRing (N+1) 1:=
  ((cartanNested N).symm.toAlgHom.comp (includeCoeffs N)).codRestrict _
    (fun F=>(actual_center_coeff_iff N _).mpr (by
      intro d
      rw [AlgHom.comp_apply]
      change (cartanNested N ((cartanNested N).symm (includeCoeffs N F))).coeff d∈relativeRing N
      rw [show cartanNested N ((cartanNested N).symm (includeCoeffs N F))=includeCoeffs N F from (cartanNested N).apply_symm_apply _]
      exact (actual_coeff_range N _).mp (AlgHom.mem_range_self _ _) d))
theorem center_map_bijective:Function.Bijective (actualCenterMap N):=by
  constructor
  · intro F G E
    apply includeCoeffs_inj N
    apply (cartanNested N).symm.injective
    exact congrArg Subtype.val E
  · intro F
    obtain ⟨G,E⟩:=(actual_coeff_range N (cartanNested N F.val)).mpr
      ((actual_center_coeff_iff N F.val).mp F.property)
    refine ⟨G,Subtype.ext ?_⟩
    change (cartanNested N).symm (includeCoeffs N G)=F.val
    change includeCoeffs N G=cartanNested N F.val at E
    rw [E,AlgEquiv.symm_apply_apply]
def singleton_factor_equiv:
    MvPolynomial (Fin 4) (relativeRing N)≃ₐ[ℂ]physicalRing (N+1) 1:=
  AlgEquiv.ofBijective (actualCenterMap N) (center_map_bijective N)
end AdS4CFT3.D4FluxActualLevelOneCenterFactor
#print axioms AdS4CFT3.D4FluxActualLevelOneCenterFactor.singleton_factor_equiv
