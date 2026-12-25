import AdS4CFT3.D4FluxActualCoexactFormLayers
import AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition
import AdS4CFT3.D4FluxActualSignedChargeDecomposition

/-! # Genuine charged and cyclic deck layers for every coexact exterior grade

The true radial source of a coexact p-form is the actual
closed/coclosed homogeneous (p+1)-form. The full Hopf generator
intertwines both differential constraints, both degrees, and
radial contraction. Each charged source lies in the finite
window |q|≤n+p+1. The exact finite geometric deck product applies
to this arbitrary exterior grade, and the genuine injective
radial Haar restriction preserves its dimension. Thus the
physical angular one- and two-form tower at every twist has the
exact rank sum of the already computed true charged joint
kernel ranks, without a Kaluza-Klein representation premise. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCoexactLensLayers
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (euler degree exterior codiff radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (closed_mem)
open D4FluxActualCoexactFormLayers (Source sourceRep sourceRep_injective coexactLayer)
open D4FluxActualHaarFormHilbertRestriction (H restrict)
open D4FluxActualSignedChargeDecomposition (grade_support euler_support tensor_bound)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open D4FluxActualNullFormGradedShell (Index)
open D4FluxActualFormHopfGenerator (hopf_euler hopf_degree hopf_d hopf_c hopf_radial)
open D4FluxActualFormChargeProjection (project project_euler project_degree project_d project_c)
open D4FluxActualFormCircleCharacter (circle circle_commute)
open D4FluxActualFiniteChargeSubspaceDecomposition (supported residues deck deck_mem exact_deck_rank)
open D4FluxActualJointChargeRecurrence (jointRank)
open D4FluxActualFormHomogeneousShellRank (closed_finite)

def sourceWindow (n p:ℕ):Finset ℤ:=
  Finset.Icc (-((n:ℤ)+(p:ℤ)+1)) ((n:ℤ)+(p:ℤ)+1)
theorem source_project (n p:ℕ) (q:ℤ) {T:Form} (h:T∈Source n p):project q T∈Source n p:=by
  have E:=(closed_mem actual _ _ _).mp h
  apply (closed_mem actual _ _ _).mpr
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [←project_euler,E.1.1.1,map_smul]
  · rw [←project_degree,E.1.1.2,map_smul]
  · rw [←project_d,E.1.2,map_zero]
  · rw [←project_c,E.2,map_zero]
theorem source_supported (n p:ℕ) {T:Form} (h:T∈Source n p):supported (sourceWindow n p) T:=by
  intro i hi
  have E:=(closed_mem actual _ _ _).mp h
  have N:=euler_support (n:=n) E.1.1.1 hi
  have P:=grade_support (p:=p+1) E.1.1.2 hi
  have K:=tensor_bound i
  rw [N,P] at K
  push_cast at K
  exact Finset.mem_Icc.mpr (abs_le.mp K)

theorem circle_source (n p:ℕ) (t:ℝ) {T:Form} (h:T∈Source n p):circle t T∈Source n p:=by
  have H:=(closed_mem actual _ _ _).mp h
  apply (closed_mem actual _ _ _).mpr
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [←circle_commute t _ hopf_euler,H.1.1.1,map_smul]
  · rw [←circle_commute t _ hopf_degree,H.1.1.2,map_smul]
  · rw [←circle_commute t _ hopf_d,H.1.2,map_zero]
  · rw [←circle_commute t _ hopf_c,H.2,map_zero]

def sourceDeck (n p k:ℕ) (m:ℤ):Submodule ℂ Form:=deck (Source n p) k m
def deckRep (n p k:ℕ) (m:ℤ):sourceDeck n p k m→ₗ[ℂ] H p:=
  (restrict p).comp ((radial actual).comp (sourceDeck n p k m).subtype)
def quotientLayer (n p k:ℕ) (m:ℤ):Submodule ℂ (H p):=LinearMap.range (deckRep n p k m)
theorem deckRep_injective (n p k:ℕ) (m:ℤ):Function.Injective (deckRep n p k m):=by
  intro T U E
  have K:sourceRep n p ⟨T.1,T.2.1⟩=sourceRep n p ⟨U.1,U.2.1⟩:=E
  exact Subtype.ext (congrArg (fun x:Source n p=>x.1) (sourceRep_injective n p K))
theorem quotient_rank (n p k:ℕ) (m:ℤ) (hk:0 < k):
    Module.finrank ℂ (quotientLayer n p k m)=
      ∑q∈residues (sourceWindow n p) k m,jointRank n (p+1) q:=by
  letI:Module.Finite ℂ (Source n p):=closed_finite n (p+1)
  rw [quotientLayer,LinearMap.finrank_range_of_inj (deckRep_injective n p k m),sourceDeck]
  exact exact_deck_rank (Source n p) (sourceWindow n p) k m hk
    (fun q T hT=>source_project n p q hT) (fun T hT=>source_supported n p hT)
theorem quotient_into_coexact (n p k:ℕ) (m:ℤ):quotientLayer n p k m ≤ coexactLayer n p:=by
  rintro _ ⟨T,rfl⟩
  exact ⟨⟨T.1,T.2.1⟩,rfl⟩
end D4FluxActualCoexactLensLayers
#print axioms AdS4CFT3.D4FluxActualCoexactLensLayers.quotient_rank
