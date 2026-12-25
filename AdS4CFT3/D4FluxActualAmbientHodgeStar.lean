import AdS4CFT3.D4FluxActualAmbientExteriorForms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # The actual ambient Euclidean Hodge star on exterior basis forms

In the standard oriented eight-dimensional coframe the Hodge star
maps the basis wedge indexed by S to the complementary wedge,
with the sign given by the inversion count of S followed by Sᶜ.
This is implemented as a genuine linear map on Mathlib's exterior
basis, not as a scalar assigned to a mode. The sign identity
shows star²=1 on four-forms and preserves this actual grade.
The polynomial Hodge map is its tensor extension. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAmbientHodgeStar
open D4FluxAmbientFormOscillator (Axis End)
open D4FluxActualAmbientExteriorForms (P A Form Cov zeroQ right)
open scoped TensorProduct
abbrev S:=Finset Axis
def cobasis:Module.Basis Axis ℂ Cov:=Pi.basisFun ℂ Axis
def exbasis:Module.Basis S ℂ A:=cobasis.ExteriorAlgebra
def complement (s:S):S:=(Finset.univ : S) \ s
theorem mem_complement (s:S) (i:Axis):i∈complement s↔i∉s:=by simp [complement]
theorem complement_complement (s:S):complement (complement s)=s:=by
  ext i;simp [mem_complement]
theorem comp_card (s:S):s.card+(complement s).card=8:=by
  have H: (complement s).card+s.card=Fintype.card Axis:=by
    rw [complement,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s),Finset.card_univ]
  simpa [add_comm] using H
def crossing (s:S):ℕ:=∑i∈s,∑j∈complement s,if j < i then 1 else 0
theorem crossing_total (s:S):crossing s+crossing (complement s)=s.card*(complement s).card:=by
  have P:crossing (complement s)=∑i∈s,∑j∈complement s,if i < j then 1 else 0:=by
    rw [crossing,complement_complement]
    exact Finset.sum_comm
  rw [P,crossing,←Finset.sum_add_distrib]
  have Q (i:Axis) (hi:i∈s) (j:Axis) (hj:j∈complement s):
      (if j < i then (1:ℕ) else 0)+(if i < j then 1 else 0)=1:=by
    have ne:i≠j:=fun h=>(mem_complement _ _).mp hj (h ▸ hi)
    rcases lt_or_gt_of_ne ne with H|H <;>simp [H,not_lt_of_ge H.le]
  calc
    _=∑i∈s,∑j∈complement s,((if j < i then (1:ℕ) else 0)+(if i < j then 1 else 0)):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib]
    _=∑i∈s,∑j∈complement s,1:=by
      apply Finset.sum_congr rfl;intro i hi
      exact Finset.sum_congr rfl (fun j hj=>Q i hi j hj)
    _=_:=by simp
def sign (s:S):ℂ:=(-1:ℂ)^crossing s
theorem sign_pair (s:S):sign s*sign (complement s)=(-1:ℂ)^(s.card*(complement s).card):=by
  rw [sign,sign,←pow_add,crossing_total]
def hodgeA:A→ₗ[ℂ] A:=exbasis.constr ℂ fun s=>sign s • exbasis (complement s)
theorem hodge_basis (s:S):hodgeA (exbasis s)=sign s • exbasis (complement s):=by
  exact Module.Basis.constr_basis _ _ _ _
theorem hodge_square_basis (s:S):hodgeA (hodgeA (exbasis s))=
    ((-1:ℂ)^(s.card*(complement s).card)) • exbasis s:=by
  rw [hodge_basis,map_smul,hodge_basis,smul_smul,sign_pair,complement_complement]

def fourForms:Submodule ℂ A:=Submodule.span ℂ {f|∃s:S,s.card=4∧f=exbasis s}
theorem hodge_four_closed {x:A} (hx:x∈fourForms):hodgeA x∈fourForms:=by
  have H:fourForms≤fourForms.comap hodgeA:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    change hodgeA (exbasis s)∈fourForms
    rw [hodge_basis]
    refine fourForms.smul_mem _ (Submodule.subset_span ⟨complement s,?_,rfl⟩)
    have E:=comp_card s
    omega
  exact H hx
theorem hodge_four_square {x:A} (hx:x∈fourForms):hodgeA (hodgeA x)=x:=by
  induction hx using Submodule.span_induction with
  | mem f hf=>
    rcases hf with ⟨s,hs,rfl⟩
    rw [hodge_square_basis]
    have hc:(complement s).card=4:=by have E:=comp_card s;omega
    rw [hs,hc]
    norm_num
  | zero=>simp
  | add f g _ _ hf hg=>simp [map_add,hf,hg]
  | smul r f _ hf=>simp [map_smul,hf]

def hodge:End Form:=right hodgeA
theorem hodge_tmul (f:P) (a:A):hodge (f⊗ₜ[ℂ]a)=f⊗ₜ[ℂ]hodgeA a:=
  D4FluxActualAmbientExteriorForms.right_tmul _ _ _
end D4FluxActualAmbientHodgeStar
#print axioms AdS4CFT3.D4FluxActualAmbientHodgeStar.hodge_four_square
#print axioms AdS4CFT3.D4FluxActualAmbientHodgeStar.hodge_tmul
