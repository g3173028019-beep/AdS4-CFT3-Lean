import AdS4CFT3.D4FluxActualABJMChiralWeylGNOProfile

/-! # Actual finite-rank protected coefficient sectors at fixed signed GNO profile

The full degree/signed-charge chiral sector has its checked
genuine Weyl coefficient basis. A prescribed unordered GNO
flux profile selects exactly a subset of those basis labels.
The corresponding coefficient restriction is equivalent to
the original Cartesian polynomial support condition that
every monomial carries that exact unordered physical GNO
profile. Extending arbitrary functions by zero gives a
complete actual basis for the fixed-profile classical
protected subspace. This is stronger than net-charge
counting but not a claim of full nonabelian quantum BPS
cohomology within a repeated-flux block. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralFixedGNOProfileSector
open MvPolynomial
open D4FluxActualABJMChiralSignedOrbitSector
  (SignedLabel signedSector labelAllowed label_allowed_assignment)
open D4FluxActualABJMChiralSignedCoefficientBasis
  (signedCoeffs signedCoefficientEquiv forget)
open D4FluxActualABJMChiralWeylGNOProfile (labelProfile fluxProfile profile_assignment)
open D4FluxActualResidualHomogeneousOrbitLabels
  (Assignment actualExponent actualExponent_surj label)
open D4FluxActualResidualHilbertSpace
  (physical_support_iff toCoeffs_label toCoeffs representative representative_label)
variable {N k D:ℕ} {Q:ℤ}
abbrev ProfileLabel (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):=
  {s:SignedLabel N k D Q//labelProfile k s.val=M}
instance (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):Fintype (ProfileLabel N k D Q M):=Fintype.ofFinite _
def profileFunctions (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):Submodule ℂ (SignedLabel N k D Q→ℂ) where
  carrier:={f|∀s,labelProfile k s.val≠M→f s=0}
  zero_mem':=by intro s _;rfl
  add_mem':=by intro f g hf hg s h;simp [hf s h,hg s h]
  smul_mem':=by intro a f hf s h;simp [hf s h]
def profileSector (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):Submodule ℂ (signedSector N k D Q):=
  (profileFunctions N k D Q M).comap (signedCoefficientEquiv N k D Q).toLinearMap
theorem intrinsic_profile_support (F:signedSector N k D Q) (M:Multiset ℤ):
    F∈profileSector N k D Q M↔∀d∈F.val.support,fluxProfile k d=M:=by
  change (∀s:SignedLabel N k D Q,labelProfile k s.val≠M→signedCoeffs F s=0)↔_
  constructor
  · intro H d hd
    have E:=((physical_support_iff (forget F).val).mp (forget F).property).1 d hd
    obtain ⟨t,rfl⟩:=actualExponent_surj d E.1 E.2
    have J:=F.property.2 _ (mem_support_iff.mp hd)
    have B:labelAllowed k Q (label t):=(label_allowed_assignment t).mpr J
    by_contra Z
    have Z':labelProfile k (label t)≠M:=by rwa [profile_assignment]
    have W:=H ⟨label t,B⟩ Z'
    change toCoeffs (forget F) (label t)=0 at W
    rw [toCoeffs_label] at W
    exact mem_support_iff.mp hd W
  · intro H s hs
    by_contra! Z
    have Z':F.val.coeff (actualExponent (representative s.val))≠0:=Z
    have E:=H _ (mem_support_iff.mpr Z')
    apply hs
    rw [←representative_label s.val,profile_assignment]
    exact E
def profileCoeffs {M:Multiset ℤ} (F:profileSector N k D Q M)
    (s:ProfileLabel N k D Q M):ℂ:=signedCoeffs F.val s.val
def extendProfile {M:Multiset ℤ} (v:ProfileLabel N k D Q M→ℂ) (s:SignedLabel N k D Q):ℂ:=by
  classical
  exact if H:labelProfile k s.val=M then v ⟨s,H⟩ else 0
def fromProfile {M:Multiset ℤ} (v:ProfileLabel N k D Q M→ℂ):profileSector N k D Q M:=
  ⟨(signedCoefficientEquiv N k D Q).symm (extendProfile v),by
    change (∀s:SignedLabel N k D Q,labelProfile k s.val≠M→
      (signedCoefficientEquiv N k D Q) ((signedCoefficientEquiv N k D Q).symm (extendProfile v)) s=0)
    intro s h
    rw [LinearEquiv.apply_symm_apply]
    simp [extendProfile,h]⟩
theorem profile_to_from {M:Multiset ℤ} (v:ProfileLabel N k D Q M→ℂ):profileCoeffs (fromProfile v)=v:=by
  funext s
  change (signedCoefficientEquiv N k D Q) ((signedCoefficientEquiv N k D Q).symm (extendProfile v)) s.val=_
  rw [LinearEquiv.apply_symm_apply]
  simp [extendProfile,s.property]
theorem profile_from_to {M:Multiset ℤ} (F:profileSector N k D Q M):fromProfile (profileCoeffs F)=F:=by
  apply Subtype.ext
  apply (signedCoefficientEquiv N k D Q).injective
  rw [fromProfile]
  change (signedCoefficientEquiv N k D Q) ((signedCoefficientEquiv N k D Q).symm (extendProfile (profileCoeffs F)))=
    (signedCoefficientEquiv N k D Q) F.val
  rw [LinearEquiv.apply_symm_apply]
  funext s
  by_cases H:labelProfile k s.val=M
  · simp only [extendProfile,dif_pos H,profileCoeffs]
    rfl
  · rw [extendProfile,dif_neg H]
    exact (F.property s H).symm
def profileCoefficientEquiv (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):
    profileSector N k D Q M≃ₗ[ℂ](ProfileLabel N k D Q M→ℂ) where
  toFun:=profileCoeffs
  invFun:=fromProfile
  left_inv:=profile_from_to
  right_inv:=profile_to_from
  map_add' F G:=by funext s;exact MvPolynomial.coeff_add _ _ _
  map_smul' a F:=by funext s;exact MvPolynomial.coeff_smul _ _ _
theorem exact_profile_sector_rank (N k D:ℕ) (Q:ℤ) (M:Multiset ℤ):
    Module.finrank ℂ (profileSector N k D Q M)=Fintype.card (ProfileLabel N k D Q M):=by
  rw [(profileCoefficientEquiv N k D Q M).finrank_eq,Module.finrank_pi_fintype]
  simp
end AdS4CFT3.D4FluxActualABJMChiralFixedGNOProfileSector
#print axioms AdS4CFT3.D4FluxActualABJMChiralFixedGNOProfileSector.intrinsic_profile_support
#print axioms AdS4CFT3.D4FluxActualABJMChiralFixedGNOProfileSector.exact_profile_sector_rank
