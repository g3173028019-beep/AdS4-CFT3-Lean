import AdS4CFT3.D4FluxActualResidualHomogeneousOrbitLabels
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Actual homogeneous residual ring Hilbert spaces

The degree-D subspace of the *actual* level-k phase/Weyl invariant
four-flavor ring has exactly one independent monomial orbit sum for
every weighted multiset label. These are functions of actual
coefficients and are proved mutually inverse to arbitrary finite
coefficient assignments. The dimension below is consequently the
true classical holomorphic finite-N Hilbert coefficient, including
all positive Cartan monopole charge distributions. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualResidualHilbertSpace
open MvPolynomial
open D4FluxActualDressedAlternantPieri (Polys)
open D4FluxActualSingleFlavorDressingImage (ActualExponent permuteSlots)
open D4FluxActualMultiflavorResidualRing (physicalRing physical_test allowed WeylInvariant)
open D4FluxActualResidualHomogeneousOrbitLabels
variable {N k D:ℕ} [NeZero k]
def sector (N k D:ℕ):Submodule ℂ (Polys N):=
  (physicalRing N k).toSubmodule ⊓ homogeneousSubmodule _ ℂ D
theorem physical_support_iff (F:Polys N):
    F∈sector N k D↔(∀d∈F.support,allowed k d ∧ d.degree=D) ∧ WeylInvariant F:=by
  change F∈physicalRing N k ∧ F∈homogeneousSubmodule _ ℂ D↔_
  rw [physical_test,mem_homogeneousSubmodule]
  constructor
  · rintro ⟨⟨H,W⟩,E⟩
    exact ⟨fun d hd=>⟨H d hd,by rw [Finsupp.degree_eq_weight_one];exact E (mem_support_iff.mp hd)⟩,W⟩
  · rintro ⟨H,W⟩
    exact ⟨⟨fun d hd=>(H d hd).1,W⟩,fun d hd=>by change d.weight (fun _=>1)=D; rw [←Finsupp.degree_eq_weight_one];exact (H d (mem_support_iff.mpr hd)).2⟩
theorem orbit_coeff (F:sector N k D) (s t:Assignment N k D)
    (H:label s=label t):F.val.coeff (actualExponent s)=F.val.coeff (actualExponent t):=by
  obtain ⟨π,rfl⟩:=(label_eq_iff s t).mp H
  have E:=coeff_rename_mapDomain (R:=ℂ) (permuteSlots π)
    ((π.prodCongr (Equiv.refl (Fin 4))).injective) F.val (actualExponent t)
  rw [((physical_support_iff F.val).mp F.property).2 π,actualExponent_permute] at E
  exact E
def representative (s:Label N k D):Assignment N k D:=Classical.choose (label_surjective s)
theorem representative_label (s:Label N k D):label (representative s)=s:=Classical.choose_spec (label_surjective s)
def toCoeffs (F:sector N k D) (s:Label N k D):ℂ:=F.val.coeff (actualExponent (representative s))
theorem toCoeffs_label (F:sector N k D) (t:Assignment N k D):
    toCoeffs F (label t)=F.val.coeff (actualExponent t):=
  orbit_coeff F _ _ (representative_label (label t))
def raw (v:Label N k D→ℂ):Polys N:=∑t:Assignment N k D,monomial (actualExponent t) (v (label t))
theorem coeff_raw (v:Label N k D→ℂ) (t:Assignment N k D):
    (raw v).coeff (actualExponent t)=v (label t):=by
  classical
  rw [raw,coeff_sum,Finset.sum_eq_single t]
  · simp
  · intro s _ H
    rw [coeff_monomial,if_neg (fun e=>H (actualExponent_injective e).symm)]
  · simp
theorem coeff_raw_outside (v:Label N k D→ℂ) (d:ActualExponent N)
    (H:¬∃t:Assignment N k D,actualExponent t=d):(raw v).coeff d=0:=by
  classical
  rw [raw,coeff_sum]
  apply Finset.sum_eq_zero;intro t _
  rw [coeff_monomial,if_neg (fun e=>H ⟨t,e.symm⟩)]
theorem raw_support (v:Label N k D→ℂ):
    ∀d∈(raw v).support,allowed k d ∧ d.degree=D:=by
  intro d hd
  have H:∃t:Assignment N k D,actualExponent t=d:=by
    by_contra E
    exact (mem_support_iff.mp hd) (coeff_raw_outside v d E)
  obtain ⟨t,rfl⟩:=H
  exact actualExponent_conditions t
theorem raw_weyl (v:Label N k D→ℂ):WeylInvariant (raw v):=by
  intro π
  rw [raw,map_sum]
  change (∑t:Assignment N k D,rename (permuteSlots π) (monomial (actualExponent t) (v (label t))))=
    ∑t:Assignment N k D,monomial (actualExponent t) (v (label t))
  have E (t:Assignment N k D):
      rename (permuteSlots π) (monomial (actualExponent t) (v (label t)))=
      monomial (actualExponent (permute π t)) (v (label (permute π t))):=by
    rw [rename_monomial,actualExponent_permute,label_permute]
  simp_rw [E]
  exact Equiv.sum_comp (permute π) (fun t:Assignment N k D=>monomial (actualExponent t) (v (label t)))
def fromCoeffs (v:Label N k D→ℂ):sector N k D:=⟨raw v,(physical_support_iff (raw v)).mpr ⟨raw_support v,raw_weyl v⟩⟩
theorem from_to (F:sector N k D):fromCoeffs (toCoeffs F)=F:=by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  change (raw (toCoeffs F)).coeff d=F.val.coeff d
  by_cases H:∃t:Assignment N k D,actualExponent t=d
  · obtain ⟨t,rfl⟩:=H;rw [coeff_raw,toCoeffs_label]
  · rw [coeff_raw_outside _ _ H]
    by_contra E
    have T:=((physical_support_iff F.val).mp F.property).1 d (mem_support_iff.mpr (Ne.symm E))
    exact H (actualExponent_surj d T.1 T.2)
theorem to_from (v:Label N k D→ℂ):toCoeffs (fromCoeffs v)=v:=by
  funext s
  change (raw v).coeff (actualExponent (representative s))=v s
  rw [coeff_raw,representative_label]
def coefficientEquiv (N k D:ℕ) [NeZero k]:sector N k D≃ₗ[ℂ](Label N k D→ℂ) where
  toFun:=toCoeffs
  invFun:=fromCoeffs
  left_inv:=from_to
  right_inv:=to_from
  map_add' F G:=by funext s;exact MvPolynomial.coeff_add _ _ _
  map_smul' a F:=by funext s;exact MvPolynomial.coeff_smul _ _ _
theorem actual_hilbert_coefficient (N k D:ℕ) [NeZero k]:
    Module.finrank ℂ (sector N k D)=Fintype.card (Label N k D):=by
  rw [(coefficientEquiv N k D).finrank_eq,Module.finrank_pi_fintype]
  simp
end AdS4CFT3.D4FluxActualResidualHilbertSpace
#print axioms AdS4CFT3.D4FluxActualResidualHilbertSpace.actual_hilbert_coefficient
