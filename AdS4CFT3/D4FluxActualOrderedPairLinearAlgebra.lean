import AdS4CFT3.D4FluxActualTensorPolynomialTT

/-! # Ordered-pair coordinate linear algebra for ambient curvature tensors

The antisymmetric two-slot coordinates and symmetric unordered
pairs of these coordinates are obtained by explicit restriction
and extension maps. These are linear isomorphisms on the actual
finite matrix spaces; no SO(8) character is used. They supply
the genuine coordinate count for the algebraic curvature
rank via its Bianchi and Ricci maps. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrderedPairLinearAlgebra
variable {I:Type*} [LinearOrder I] [Fintype I]
abbrev Mat (I:Type*):=I→I→ℂ
def Lower (I:Type*) [LT I]:= {p:I×I//p.1<p.2}
def Upper (I:Type*) [LE I]:= {p:I×I//p.1≤p.2}
def skew (I:Type*) [LinearOrder I]:Submodule ℂ (Mat I) where
  carrier:={M|∀i j,M i j= -M j i}
  zero_mem':=by simp
  add_mem':=by
    intro a b ha hb i j
    simp only [Pi.add_apply,ha i j,hb i j,neg_add]
  smul_mem':=by
    intro r a ha i j
    simp only [Pi.smul_apply,ha i j,smul_neg]
def sym (I:Type*) [LinearOrder I]:Submodule ℂ (Mat I) where
  carrier:={M|∀i j,M i j=M j i}
  zero_mem':=by simp
  add_mem':=by
    intro a b ha hb i j
    simp only [Pi.add_apply,ha i j,hb i j]
  smul_mem':=by
    intro r a ha i j
    simp only [Pi.smul_apply,ha i j]
def skewExtend (f:Lower I→ℂ) (i j:I):ℂ:=
  if h : i < j then f ⟨(i,j),h⟩ else if h : j < i then -f ⟨(j,i),h⟩ else 0
def symExtend (f:Upper I→ℂ) (i j:I):ℂ:=
  if h : i ≤ j then f ⟨(i,j),h⟩ else f ⟨(j,i),le_of_lt (lt_of_not_ge h)⟩
theorem skewExtend_mem (f:Lower I→ℂ):skewExtend f∈skew I:=by
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [skewExtend,h,not_lt_of_ge h.le]
  · simp [skewExtend]
  · simp [skewExtend,h,not_lt_of_ge h.le]
theorem symExtend_mem (f:Upper I→ℂ):symExtend f∈sym I:=by
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [symExtend,h.le,not_le_of_gt h]
  · rfl
  · simp [symExtend,h.le,not_le_of_gt h]
theorem skew_diag (M:skew I) (i:I):M.1 i i=0:=by
  have h:=M.2 i i
  linear_combination h/2
theorem skewExtend_restrict (M:skew I):skewExtend (fun p:Lower I=>M.1 p.1.1 p.1.2)=M.1:=by
  funext i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [skewExtend,h]
  · simp [skewExtend,skew_diag]
  · simp [skewExtend,h,not_lt_of_ge h.le,M.2 i j]
theorem symExtend_restrict (M:sym I):symExtend (fun p:Upper I=>M.1 p.1.1 p.1.2)=M.1:=by
  funext i j
  by_cases h : i ≤ j
  · simp [symExtend,h]
  · simp [symExtend,h,M.2 i j]
def skewEquiv:skew I≃ₗ[ℂ](Lower I→ℂ) where
  toFun M p:=M.1 p.1.1 p.1.2
  invFun f:=⟨skewExtend f,skewExtend_mem f⟩
  left_inv M:=Subtype.ext (skewExtend_restrict M)
  right_inv f:=by funext p;exact dif_pos p.2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def symEquiv:sym I≃ₗ[ℂ](Upper I→ℂ) where
  toFun M p:=M.1 p.1.1 p.1.2
  invFun f:=⟨symExtend f,symExtend_mem f⟩
  left_inv M:=Subtype.ext (symExtend_restrict M)
  right_inv f:=by funext p;exact dif_pos p.2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
end D4FluxActualOrderedPairLinearAlgebra
#print axioms AdS4CFT3.D4FluxActualOrderedPairLinearAlgebra.skewEquiv
#print axioms AdS4CFT3.D4FluxActualOrderedPairLinearAlgebra.symEquiv
