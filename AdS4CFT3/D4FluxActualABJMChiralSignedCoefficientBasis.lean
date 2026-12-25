import AdS4CFT3.D4FluxActualABJMChiralSignedOrbitSector

/-! # Actual finite-rank signed chiral GNO/Weyl coefficient basis

Restrict the checked level-one full actual Weyl coefficient
equivalence to the subset of genuine row multiset labels
satisfying signed level-k Gauss divisibility and exact total
signed Hopf charge. Every coefficient function on that subset
extends by zero; its actual orbit polynomial is in the
signed physical sector. Conversely support excludes every
forbidden coefficient. Thus the coefficient basis is complete,
faithful and finite with exact dimension, not merely a
combinatorial prediction of the chiral counting. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis
open MvPolynomial
open D4FluxActualABJMChiralSignedOrbitSector
open D4FluxActualResidualHomogeneousOrbitLabels
  (Label Assignment label actualExponent actualExponent_surj)
open D4FluxActualResidualHilbertSpace
  (sector physical_support_iff toCoeffs fromCoeffs toCoeffs_label to_from from_to coefficientEquiv)
variable {N k D:ℕ} {Q:ℤ}
def forget (F:signedSector N k D Q):sector N 1 D:=⟨F.val,F.property.1⟩
def signedCoeffs (F:signedSector N k D Q) (s:SignedLabel N k D Q):ℂ:=
  toCoeffs (forget F) s.val
def extend (v:SignedLabel N k D Q→ℂ) (s:Label N 1 D):ℂ:=by
  classical
  exact
    if H:labelAllowed k Q s then v ⟨s,H⟩ else 0
theorem extend_allowed (v:SignedLabel N k D Q→ℂ) (s:SignedLabel N k D Q):
    extend v s.val=v s:=by simp [extend,s.property]
theorem extend_forbidden (v:SignedLabel N k D Q→ℂ) (s:Label N 1 D) (h:¬labelAllowed k Q s):
    extend v s=0:=by simp [extend,h]
theorem actual_extended_support (v:SignedLabel N k D Q→ℂ):
    (fromCoeffs (extend v)).val∈signedSupport N k Q:=by
  intro d hd
  let F:sector N 1 D:=fromCoeffs (extend v)
  have E:=((physical_support_iff F.val).mp F.property).1 d (mem_support_iff.mpr hd)
  obtain ⟨t,rfl⟩:=actualExponent_surj d E.1 E.2
  have C:toCoeffs F (label t)=F.val.coeff (actualExponent t):=toCoeffs_label F t
  have R:toCoeffs F (label t)=extend v (label t):=by
    change toCoeffs (fromCoeffs (extend v)) (label t)=_
    rw [to_from]
  have H:labelAllowed k Q (label t):=by
    by_contra Z
    exact hd (C.symm.trans (R.trans (extend_forbidden v _ Z)))
  exact (label_allowed_assignment t).mp H
def fromSignedCoeffs (v:SignedLabel N k D Q→ℂ):signedSector N k D Q:=
  ⟨(fromCoeffs (extend v)).val,⟨(fromCoeffs (extend v)).property,actual_extended_support v⟩⟩
theorem signed_to_from (v:SignedLabel N k D Q→ℂ):signedCoeffs (fromSignedCoeffs v)=v:=by
  funext s
  change toCoeffs (fromCoeffs (extend v)) s.val=v s
  rw [to_from,extend_allowed]
theorem extension_recovery (F:signedSector N k D Q):extend (signedCoeffs F)=toCoeffs (forget F):=by
  funext s
  by_cases H:labelAllowed k Q s
  · exact extend_allowed (signedCoeffs F) ⟨s,H⟩
  · rw [extend_forbidden _ _ H]
    exact (no_forbidden_coefficient F s H).symm
theorem signed_from_to (F:signedSector N k D Q):fromSignedCoeffs (signedCoeffs F)=F:=by
  apply Subtype.ext
  change (fromCoeffs (extend (signedCoeffs F))).val=F.val
  rw [extension_recovery,from_to]
  rfl
def signedCoefficientEquiv (N k D:ℕ) (Q:ℤ):
    signedSector N k D Q≃ₗ[ℂ](SignedLabel N k D Q→ℂ) where
  toFun:=signedCoeffs
  invFun:=fromSignedCoeffs
  left_inv:=signed_from_to
  right_inv:=signed_to_from
  map_add' F G:=by funext s;exact MvPolynomial.coeff_add _ _ _
  map_smul' a F:=by funext s;exact MvPolynomial.coeff_smul _ _ _
theorem actual_signed_rank (N k D:ℕ) (Q:ℤ):
    Module.finrank ℂ (signedSector N k D Q)=Fintype.card (SignedLabel N k D Q):=by
  rw [(signedCoefficientEquiv N k D Q).finrank_eq,Module.finrank_pi_fintype]
  simp
end AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis.signedCoefficientEquiv
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis.actual_signed_rank
