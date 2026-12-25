import AdS4CFT3.D4FluxActualABJMChiralSignedGaussGrades
import AdS4CFT3.D4FluxActualResidualHilbertSpace

/-! # Genuine signed physical chiral homogeneous/charge sectors

The level-one (unrestricted residual phase) actual finite
Weyl-invariant homogeneous sector already has its complete
orbit coefficient dictionary. The signed level-k chiral
sector of degree D and exact *signed* Hopf charge Q is
its actual submodule with row charge divisibility and total
charge support, not the same-Y k sector. Label admissibility
is a predicate of the true unordered multiset of rows and
is equivalent to the actual Cartesian support conditions.
This permits an exact restriction of the existing full
coefficient equivalence without a new dimension assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedOrbitSector
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (row WeylInvariant)
open D4FluxActualABJMChiralSignedRowSelection (signedAllowed signedWeight chiralRing signed_physical_test)
open D4FluxActualABJMChiralSignedGaussGrades (signedTotal)
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment Label RowAlphabet label actualExponent actualExponent_conditions)
open D4FluxActualResidualHilbertSpace (sector physical_support_iff toCoeffs representative representative_label)
open D4FluxActualFiniteTupleWeylOrbits (bag)
variable {N k D:ℕ} {Q:ℤ}
def signedSupport (N k:ℕ) (Q:ℤ):Submodule ℂ (Polys N) where
  carrier:={F|∀d,F.coeff d≠0→signedAllowed k d∧signedTotal d=Q}
  zero_mem':=by intro d hd;simpa using hd
  add_mem':=by
    intro F G hF hG d hd
    by_cases H:F.coeff d=0
    · apply hG d
      intro J
      exact hd (by rw [MvPolynomial.coeff_add,H,J,zero_add])
    · exact hF d H
  smul_mem':=by
    intro a F hf d hd
    apply hf d
    intro H
    exact hd (by rw [MvPolynomial.coeff_smul,H,smul_zero])
def signedSector (N k D:ℕ) (Q:ℤ):Submodule ℂ (Polys N):=
  sector N 1 D⊓signedSupport N k Q
theorem actual_signed_sector [NeZero k] (F:Polys N):
    F∈signedSector N k D Q ↔
      F∈chiralRing N k∧F.IsHomogeneous D∧
      ∀d∈F.support,signedTotal d=Q:=by
  change (F∈sector N 1 D∧F∈signedSupport N k Q)↔_
  rw [physical_support_iff,signed_physical_test]
  change ((∀d∈F.support,D4FluxActualMultiflavorResidualRing.allowed 1 d∧d.degree=D)∧WeylInvariant F)∧
    (∀d,F.coeff d≠0→signedAllowed k d∧signedTotal d=Q)↔_
  constructor
  · rintro ⟨⟨H,W⟩,S⟩
    refine ⟨⟨fun d hd=>(S d (mem_support_iff.mp hd)).1,W⟩,?_,fun d hd=>(S d (mem_support_iff.mp hd)).2⟩
    intro d hd
    have E: d.degree=D:=(H d (mem_support_iff.mpr hd)).2
    rw [Finsupp.degree_eq_weight_one] at E
    exact E
  · rintro ⟨⟨H,W⟩,E,S⟩
    refine ⟨⟨fun d hd=>⟨fun i=>one_dvd _,?_⟩,W⟩,fun d hd=>⟨H d (mem_support_iff.mpr hd),S d (mem_support_iff.mpr hd)⟩⟩
    rw [Finsupp.degree_eq_weight_one]
    exact E (mem_support_iff.mp hd)
def labelCharge (s:Label N 1 D):ℤ:=(s.val.val.map (fun r=>signedWeight r.val)).sum
def labelAllowed (k:ℕ) (Q:ℤ) (s:Label N 1 D):Prop:=
  (∀r∈s.val.val,(k:ℤ)∣signedWeight r.val)∧labelCharge s=Q
abbrev SignedLabel (N k D:ℕ) (Q:ℤ):={s:Label N 1 D//labelAllowed k Q s}
instance (N k D:ℕ) (Q:ℤ):Fintype (SignedLabel N k D Q):=Fintype.ofFinite _
theorem label_charge_assignment (t:Assignment N 1 D):
    labelCharge (label t)=signedTotal (actualExponent t):=by
  simp [labelCharge,label,bag,signedTotal,List.sum_ofFn]
  rfl
theorem label_allowed_assignment (t:Assignment N 1 D):
    labelAllowed k Q (label t)↔signedAllowed k (actualExponent t)∧signedTotal (actualExponent t)=Q:=by
  rw [labelAllowed,label_charge_assignment]
  constructor
  · rintro ⟨H,S⟩
    refine ⟨?_,S⟩
    intro i
    exact H (t.val i) (by simp [label,bag])
  · rintro ⟨H,S⟩
    refine ⟨?_,S⟩
    intro r hr
    change r∈(List.ofFn t.val:Multiset (RowAlphabet 1 D)) at hr
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
    exact H i
theorem no_forbidden_coefficient (F:signedSector N k D Q) (s:Label N 1 D)
    (h:¬labelAllowed k Q s):
    toCoeffs (⟨F.val,F.property.1⟩:sector N 1 D) s=0:=by
  by_contra H
  have E:F.val.coeff (actualExponent (representative s))≠0:=H
  have S:=F.property.2 (actualExponent (representative s)) E
  apply h
  rw [←representative_label s,label_allowed_assignment]
  exact S
end AdS4CFT3.D4FluxActualABJMChiralSignedOrbitSector
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedOrbitSector.actual_signed_sector
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedOrbitSector.no_forbidden_coefficient
