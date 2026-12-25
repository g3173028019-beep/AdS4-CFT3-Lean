import AdS4CFT3.D4FluxActualFiniteChargeSupport

/-! # Exact finite deck product for every charge-stable bounded polynomial subspace

Extract the reusable algebraic mechanism behind the signed
middle-form deck rank: if an actual polynomial exterior-vector
subspace is stable under all genuine charge projections and all
its nonzero null basis coordinates have weights in a given
finite window, then its geometric circle deck character sector
is exactly the product of the allowed fixed-charge subspaces.
The explicit inverse is the finite sum of genuine projections,
and this identity needs no representation theory input. It
applies to every exterior grade of the closed differential
kernels, including internal one- and two-form angular sources. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
open D4FluxActualAmbientExteriorForms (Form)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open D4FluxActualNullFormGradedShell (Index)
open D4FluxActualFormHopfGenerator (charge)
open D4FluxActualFormChargeProjection (project project_charge project_same project_other project_coeff)
open D4FluxActualFormCircleCharacter (circle angle phase actual_deck_character circle_charged deck_phase_iff)
open D4FluxActualChargedHarmonicRank (charged charged_finite)

def decomposed (M:Submodule ℂ Form) (W:Finset ℤ) (k:ℕ) (m:ℤ) (hk:0 < k)
    (stable:∀q:ℤ,∀T∈M,project q T∈M) (bounded:∀T∈M,supported W T):
    deck M k m≃ₗ[ℂ] (∀q:Residue W k m,charged M q.1) where
  toFun T q:=⟨project q.1 T.1,⟨stable q.1 T.1 T.2.1,project_charge q.1 T.1⟩⟩
  invFun v:=⟨∑q:Residue W k m,(v q).1,(deck M k m).sum_mem
    (fun q _=>allowed_charge_deck M hk (Finset.mem_filter.mp q.2).2 (v q).2)⟩
  left_inv T:=by
    apply Subtype.ext
    change ∑q:Residue W k m,project q.1 T.1=T.1
    have E:=finite_reconstruct _ (deck_support hk (bounded T.1 T.2.1) ((deck_mem _ _ _ _).mp T.2).2)
    calc
      _=∑q∈residues W k m,project q T.1:=by
        rw [←Finset.attach_eq_univ]
        exact Finset.sum_attach (residues W k m) (fun q=>project q T.1)
      _=T.1:=E
  right_inv v:=by
    funext q
    apply Subtype.ext
    change project q.1 (∑r:Residue W k m,(v r).1)=(v q).1
    rw [map_sum,Finset.sum_eq_single q]
    · exact project_same (v q).2.2
    · intro r _ hn
      exact project_other (v r).2.2 (fun H=>hn (Subtype.ext H))
    · simp
  map_add' T U:=by funext q;apply Subtype.ext;exact map_add _ _ _
  map_smul' r T:=by funext q;apply Subtype.ext;exact map_smul _ _ _
local instance chargedFinite (M:Submodule ℂ Form) [Module.Finite ℂ M] (q:ℤ):Module.Finite ℂ (charged M q):=
  charged_finite M q
local instance chargedFree (M:Submodule ℂ Form) (q:ℤ):Module.Free ℂ (charged M q):=
  Module.Free.of_divisionRing ℂ (↥(charged M q))
theorem exact_deck_rank (M:Submodule ℂ Form) [Module.Finite ℂ M] (W:Finset ℤ) (k:ℕ) (m:ℤ) (hk:0 < k)
    (stable:∀q:ℤ,∀T∈M,project q T∈M) (bounded:∀T∈M,supported W T):
    Module.finrank ℂ (deck M k m)=∑q∈residues W k m,Module.finrank ℂ (charged M q):=by
  have E:=(decomposed M W k m hk stable bounded).finrank_eq
  rw [Module.finrank_pi_fintype] at E
  rw [E,←Finset.attach_eq_univ]
  exact Finset.sum_attach (residues W k m) (fun q=>Module.finrank ℂ (charged M q))
end D4FluxActualFiniteChargeSubspaceDecomposition
#print axioms AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition.decomposed
#print axioms AdS4CFT3.D4FluxActualFiniteChargeSubspaceDecomposition.exact_deck_rank
