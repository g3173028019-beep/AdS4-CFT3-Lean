import AdS4CFT3.D4FluxActualFormCircleCharacter
import AdS4CFT3.D4FluxActualChargedHarmonicRank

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
set_option maxHeartbeats 180000
open D4FluxActualAmbientExteriorForms (Form)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualNullFormBasisCharge (tensorWeight)
open D4FluxActualNullFormGradedShell (Index)
open D4FluxActualFormHopfGenerator (charge)
open D4FluxActualFormChargeProjection (project project_charge project_same project_other project_coeff)
open D4FluxActualFormCircleCharacter (circle angle phase actual_deck_character circle_charged deck_phase_iff)
open D4FluxActualChargedHarmonicRank (charged charged_finite)

def supported (W:Finset ℤ) (T:Form):Prop:=
  ∀i:Index,nullTensorBasis.repr T i≠0→tensorWeight i.1 i.2∈W
theorem finite_reconstruct (W:Finset ℤ) {T:Form} (H:supported W T):
    ∑q∈W,project q T=T:=by
  apply nullTensorBasis.repr.injective
  ext i
  change nullTensorBasis.coord i (∑q∈W,project q T)=nullTensorBasis.coord i T
  rw [map_sum]
  change (∑q∈W,nullTensorBasis.repr (project q T) i)=nullTensorBasis.repr T i
  have E:(∑q∈W,nullTensorBasis.repr (project q T) i)=
      ∑q∈W,if tensorWeight i.1 i.2=q then nullTensorBasis.repr T i else 0:=by
    apply Finset.sum_congr rfl
    intro q _
    exact project_coeff q T i
  rw [E]
  by_cases hn:nullTensorBasis.repr T i=0
  · simp [hn]
  · rw [Finset.sum_eq_single_of_mem _ (H i hn)]
    · simp
    · intro q _ ne
      simp [Ne.symm ne]
def residues (W:Finset ℤ) (k:ℕ) (m:ℤ):Finset ℤ:=W.filter (fun q=>(k:ℤ)∣q-m)
def deck (M:Submodule ℂ Form) (k:ℕ) (m:ℤ):Submodule ℂ Form:=
  M⊓LinearMap.ker (circle (angle k)-phase m (angle k) • LinearMap.id)
theorem deck_mem (M:Submodule ℂ Form) (k:ℕ) (m:ℤ) (T:Form):
    T∈deck M k m↔T∈M∧circle (angle k) T=phase m (angle k) • T:=by
  simp [deck,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
theorem deck_support {W:Finset ℤ} {k:ℕ} (hk:0 < k) {m:ℤ} {T:Form} (h:supported W T)
    (hT:circle (angle k) T=phase m (angle k) • T):supported (residues W k m) T:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨h i hi,((actual_deck_character hk m T).mp hT) i hi⟩
theorem allowed_charge_deck (M:Submodule ℂ Form) {k:ℕ} (hk:0 < k) {m q:ℤ}
    (hQ:(k:ℤ)∣q-m) {T:Form} (hT:T∈charged M q):T∈deck M k m:=by
  apply (deck_mem _ _ _ _).mpr
  rw [circle_charged _ hT.2,(deck_phase_iff hk _ _).mpr hQ]
  exact ⟨hT.1,rfl⟩
abbrev Residue (W:Finset ℤ) (k:ℕ) (m:ℤ):={q:ℤ//q∈residues W k m}
end D4FluxActualFiniteChargeSubspaceDecomposition
