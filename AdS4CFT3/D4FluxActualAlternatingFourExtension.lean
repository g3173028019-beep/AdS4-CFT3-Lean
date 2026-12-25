import AdS4CFT3.D4FluxActualAlternatingFourCoordinates
import AdS4CFT3.D4FluxActualExteriorBasisCreation

/-! # Actual exterior-algebra extension of alternating four coefficients

A function on increasing four-axis subsets is extended by
evaluation of the corresponding linear functional on the
genuine ordered exterior product in the actual zero-quadratic
Clifford algebra. The checked exterior CAR gives all three
adjacent antisymmetries, and evaluation on each ordered subset
recovers its own input coefficient. Together with sorting
uniqueness this is a linear coordinate isomorphism, yielding
the exact rank 70 of alternating four-slot tensors. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualAlternatingFourExtension
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (A wA cov)
open D4FluxActualAmbientHodgeStar (S exbasis)
open D4FluxActualExteriorBasisCreation (wedge_anti basis_sorted)
open D4FluxActualAlternatingFourCoordinates

def altSpace:Submodule ℂ Four where
  carrier:={W|alternating W}
  zero_mem':=by simp [alternating]
  add_mem':=by
    intro W V h g
    refine ⟨?_,?_,?_⟩ <;>intro i a j b
    · simp only [Pi.add_apply,h.1 i a j b,g.1 i a j b,neg_add]
    · simp only [Pi.add_apply,h.2.1 i a j b,g.2.1 i a j b,neg_add]
    · simp only [Pi.add_apply,h.2.2 i a j b,g.2.2 i a j b,neg_add]
  smul_mem':=by
    intro r W h
    refine ⟨?_,?_,?_⟩ <;>intro i a j b
    · simp only [Pi.smul_apply,h.1 i a j b,smul_neg]
    · simp only [Pi.smul_apply,h.2.1 i a j b,smul_neg]
    · simp only [Pi.smul_apply,h.2.2 i a j b,smul_neg]

def evalForm (W:Quad→ℂ):A→ₗ[ℂ]ℂ:=
  ∑s:Quad,W s • exbasis.coord s.1
theorem evalForm_basis (W:Quad→ℂ) (s:Quad):evalForm W (exbasis s.1)=W s:=by
  simp only [evalForm,LinearMap.sum_apply,LinearMap.smul_apply,Module.Basis.coord_apply,
    Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro q _ h
    have H:s.1≠q.1:=fun E=>h (Subtype.ext E.symm)
    simp [H]
  · simp

def wedge4 (i a j b:Axis):A:=wA i (wA a (wA j (wA b 1)))
def extend4 (W:Quad→ℂ):Four:=fun i a j b=>evalForm W (wedge4 i a j b)
theorem extend4_alt (W:Quad→ℂ):alternating (extend4 W):=by
  refine ⟨?_,?_,?_⟩ <;>intro i a j b
  · unfold extend4 wedge4
    rw [wedge_anti i a,map_neg]
  · unfold extend4 wedge4
    rw [wedge_anti a j,map_neg,map_neg]
  · unfold extend4 wedge4
    rw [wedge_anti j b,map_neg,map_neg,map_neg]

theorem ordered_wedge (s:Quad):
    wedge4 (ordered s 0) (ordered s 1) (ordered s 2) (ordered s 3)=exbasis s.1:=by
  rw [basis_sorted]
  have E:s.1.sort=(List.finRange 4).map (ordered s):=
    (Finset.listMap_orderEmbOfFin_finRange s.1 s.2).symm
  rw [E,List.map_map]
  rfl
theorem read_extend (W:Quad→ℂ) (s:Quad):read4 (extend4 W) s=W s:=by
  unfold read4 eval extend4
  rw [ordered_wedge,evalForm_basis]
theorem extend_read (W:altSpace):extend4 (read4 W.1)=W.1:=by
  have h:alternating (extend4 (read4 W.1)-W.1):=by
    have H:=extend4_alt (read4 W.1)
    refine ⟨?_,?_,?_⟩ <;>intro i a j b
    · simp only [Pi.sub_apply,H.1 i a j b,W.2.1 i a j b,neg_sub]
    · simp only [Pi.sub_apply,H.2.1 i a j b,W.2.2.1 i a j b,neg_sub]
    · simp only [Pi.sub_apply,H.2.2 i a j b,W.2.2.2 i a j b,neg_sub]
  apply sub_eq_zero.mp
  apply read4_injective_zero h
  intro s
  change read4 (extend4 (read4 W.1)) s-read4 W.1 s=0
  rw [read_extend,sub_self]
def altEquiv:altSpace≃ₗ[ℂ](Quad→ℂ) where
  toFun W:=read4 W.1
  invFun W:=⟨extend4 W,extend4_alt W⟩
  left_inv W:=Subtype.ext (extend_read W)
  right_inv W:=funext (read_extend W)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem alt_rank:Module.finrank ℂ altSpace=70:=by
  rw [altEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card]
  rw [Set.powersetCard.card]
  decide
end D4FluxActualAlternatingFourExtension
#print axioms AdS4CFT3.D4FluxActualAlternatingFourExtension.alt_rank
