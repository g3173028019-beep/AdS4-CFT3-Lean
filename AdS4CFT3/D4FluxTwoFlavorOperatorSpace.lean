import AdS4CFT3.D4FluxTwoFlavorHomogeneousWeight
import Mathlib.Data.Sym.Card

/-! # Vector space and number of equal-flux rank-two two-flavor operators

Pullback of a homogeneous polynomial in three binary-form coefficients
gives a genuine polynomial in all eight entries of two microscopic
color fields. It exhausts the regular fixed-character space and is
injective. Thus each determinant weight p contributes (p+2 choose 2)
regular polynomial dressings. This is not an independent assumption of
a symmetric-product quantization: it is derived from the two-node
color action, and applies to the specified chiral two-flavor sector. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorOperatorSpace
open Matrix Complex
open D4FluxTwoFlavorColorLaw (Ind P val law inputs first second packs)
open D4FluxTwoFlavorDeterminantPencil (M Triple coefficients sectionA sectionB onto)
open D4FluxTwoFlavorInvariantCoordinates (CoeffPolynomial triples_regular)
open D4FluxTwoFlavorHomogeneousWeight (classification converse)
def generator (i:Fin 3):P 2:=(triples_regular (@first 2) (@second 2)
    (fun x y=>D4FluxHolomorphicColorExtension.coord (false,(x,y)))
    (fun x y=>D4FluxHolomorphicColorExtension.coord (true,(x,y))) i).choose
theorem generator_eval (A B:M) (i:Fin 3):val (generator i) A B=coefficients A B i:=
  (triples_regular (@first 2) (@second 2)
    (fun x y=>D4FluxHolomorphicColorExtension.coord (false,(x,y)))
    (fun x y=>D4FluxHolomorphicColorExtension.coord (true,(x,y))) i).choose_spec (inputs A B)
def pull:CoeffPolynomial→ₐ[ℂ]P 2:=MvPolynomial.aeval generator
theorem pull_eval (Q:CoeffPolynomial) (A B:M):val (pull Q) A B=MvPolynomial.eval (coefficients A B) Q := by
  change MvPolynomial.eval (inputs A B) (MvPolynomial.eval₂Hom MvPolynomial.C generator Q)=_
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  · ext z;simp
  · funext i;exact generator_eval A B i
theorem pull_injective:Function.Injective pull:=by
  intro Q R eq;apply MvPolynomial.funext;intro v
  have p:=congrArg (fun F=>val F (sectionA v) (sectionB v)) eq
  simpa only [pull_eval,onto] using p
def space (p:ℕ):Submodule ℂ (P 2) where
  carrier:={F|law p F}
  zero_mem':=by intro U V A B;simp [val]
  add_mem':=by
    intro F G h g U V A B;change _=_
    have q:=h U V A B;have r:=g U V A B
    simpa [val,map_add,mul_add] using congrArg₂ (·+·) q r
  smul_mem':=by
    intro a F h U V A B;have q:=h U V A B;change val (a•F) _ _=_*val (a•F) A B
    simp only [val,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C];change a*val F _ _=_*(a*val F A B);rw [q];ring
def lift (p:ℕ):MvPolynomial.homogeneousSubmodule (Fin 3) ℂ p→ₗ[ℂ]space p where
  toFun Q:=⟨pull Q.val,converse Q.val Q.property (pull_eval Q.val)⟩
  map_add' _ _:=Subtype.ext (map_add ..)
  map_smul' a Q:=Subtype.ext (pull.toLinearMap.map_smul a Q.val)
theorem bijective (p:ℕ):Function.Bijective (lift p):=by
  constructor
  · intro X Y h;exact Subtype.ext (pull_injective (congrArg Subtype.val h))
  · rintro ⟨F,H⟩
    obtain ⟨Q,⟨d,h⟩,_⟩:=(classification F).mp H
    refine ⟨⟨Q,d⟩,Subtype.ext ?_⟩
    change pull Q=F;apply MvPolynomial.funext;intro x
    have r:=((pull_eval Q (first x) (second x)).trans (h (first x) (second x)).symm)
    simpa [val,packs] using r
def equiv (p:ℕ):MvPolynomial.homogeneousSubmodule (Fin 3) ℂ p≃ₗ[ℂ]space p:=
  LinearEquiv.ofBijective (lift p) (bijective p)
theorem dimension (p:ℕ):Module.finrank ℂ (space p)=(p+2).choose 2:=by
  rw [←(equiv p).finrank_eq,MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  let S:Set (Fin 3→₀ℕ):={e|e.degree=p}
  letI :Fintype S:=Fintype.ofEquiv _ (Sym.equivNatSum (Fin 3) p)
  change Module.finrank ℂ (AddMonoidAlgebra.supported ℂ ℂ S)=_
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R:=ℂ) (S:=ℂ) S).finrank_eq]
  simp only [Module.finrank_finsupp_self]
  let e : Sym (Fin 3) p≃S:=Sym.equivNatSum (Fin 3) p
  rw [←Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show 3+p-1=p+2 by omega,←Nat.choose_symm (n:=p+2) (k:=p) (by omega)]
  congr 1;omega
end AdS4CFT3.D4FluxTwoFlavorOperatorSpace
#print axioms AdS4CFT3.D4FluxTwoFlavorOperatorSpace.dimension
