import AdS4CFT3.D4FluxIndependentBlockSeparation

/-! # Arbitrarily many distinct GNO stacks with repeated multiplicities

The input is a finite list (n_c,p_c) of residual color multiplicities
and nonnegative determinant weights. In the aligned positive GNO
sector p_c=k m_c. The physical space is defined by the actual
two-flavor matrix law in each color, holding *all other field
configurations* fixed. It is not defined by a tensor product.
The space is canonically parametrized in fixed occupation
coordinates by arbitrary complex coefficients on the product of
unordered color occupations. This proves the complete finite-stack
dimension, including empty assembly and enhanced multiplicities. -/
noncomputable section
namespace AdS4CFT3.D4FluxAllStrataDressingSpace
open Module
open D4FluxIndependentBlockSeparation (Field joined separates assemble)
open D4FluxAnyRankWeylCoefficientSpace (States)
abbrev Blocks:=List (ℕ×ℕ)
@[reducible] def Fields:Blocks→Type
  | []=>Unit
  | a::t=>Field a.1×Fields t
@[reducible] def Labels:Blocks→Type
  | []=>Unit
  | a::t=>States a.1 a.2×Labels t
def sector:(t:Blocks)→Submodule ℂ (Fields t→ℂ)
  | []=>⊤
  | a::t=>joined a.1 a.2 (sector t)
def curry (α β:Type):((α×β)→ℂ)≃ₗ[ℂ](α→β→ℂ) where
  toFun f:=fun x y=>f (x,y)
  invFun f:=fun z=>f z.1 z.2
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def dictionary:(t:Blocks)→(Labels t→ℂ)≃ₗ[ℂ]sector t
  | []=>by exact (Submodule.topEquiv (R:=ℂ) (M:=Unit→ℂ)).symm
  | a::t=>(curry (States a.1 a.2) (Labels t)).trans <|
    (LinearEquiv.piCongrRight (fun _:States a.1 a.2=>dictionary t)).trans (separates a.1 a.2 (sector t))
theorem evaluation_cons (a:ℕ×ℕ) (t:Blocks) (z:Labels (a::t)→ℂ)
    (x:Field a.1) (y:Fields t):
    (dictionary (a::t) z).val (x,y)=∑s,D4FluxIndependentBlockSeparation.wave s x*
      (dictionary t (fun u=>z (s,u))).val y:=rfl
instance finiteLabels:(t:Blocks)→Fintype (Labels t)
  | []=>inferInstanceAs (Fintype Unit)
  | a::t=>by
    letI:Fintype (Labels t):=finiteLabels t
    exact inferInstanceAs (Fintype (States a.1 a.2×Labels t))
def count (t:Blocks):ℕ:=(t.map fun a=>(a.1+a.2).choose a.1).prod
theorem label_count (t:Blocks):Fintype.card (Labels t)=count t := by
  induction t with
  | nil=>rfl
  | cons a t ih=>
    change Fintype.card (States a.1 a.2×Labels t)=_
    rw [Fintype.card_prod,ih]
    simp [States,count,Sym.card_sym_eq_choose,show a.2+1+a.1-1=a.1+a.2 by omega]
theorem dimension (t:Blocks):Module.finrank ℂ (sector t)=count t := by
  rw [←(dictionary t).finrank_eq,Module.finrank_pi_fintype];simpa using label_count t
instance finiteSector (t:Blocks):FiniteDimensional ℂ (sector t):=
  FiniteDimensional.of_injective (dictionary t).symm.toLinearMap (dictionary t).symm.injective
end AdS4CFT3.D4FluxAllStrataDressingSpace
#print axioms AdS4CFT3.D4FluxAllStrataDressingSpace.dimension
