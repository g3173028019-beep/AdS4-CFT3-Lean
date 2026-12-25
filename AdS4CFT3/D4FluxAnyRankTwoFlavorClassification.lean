import AdS4CFT3.D4FluxAnyRankPencilIndependence
import AdS4CFT3.D4FluxAnyRankWeylCoefficientSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Exact arbitrary-rank two-flavor color-operator dictionary

For every finite color multiplicity n and nonnegative CS determinant
weight p, the regular two-matrix U(n)×U(n) semi-invariants are
isomorphic to homogeneous degree-p polynomials in the n+1 binary
coefficients of det(tA+B). In particular their dimension is
(n+p choose n), exactly the number of unordered n-tuples of
single-color binary flavor occupations. The proof combines an actual
microscopic construction, its homogeneous injectivity, and the
independent Weyl upper bound (even on singular color configurations).
It does not identify the entire interacting OPE with a polynomial ring. -/
noncomputable section
namespace AdS4CFT3.D4FluxAnyRankTwoFlavorClassification
open MvPolynomial Matrix Complex
open D4FluxTwoFlavorColorLaw (law val)
open D4FluxAnyRankPencilOperators (Coords coefficients lift lift_eval homogeneous_law)
open D4FluxAnyRankWeylCoefficientSpace (space upper)
abbrev Source (n p:ℕ):=homogeneousSubmodule (Fin (n+1)) ℂ p
def map (n p:ℕ):Source n p→ₗ[ℂ]space n p where
  toFun Q:=⟨lift n Q.val,homogeneous_law Q.val Q.property⟩
  map_add' _ _:=Subtype.ext (map_add ..)
  map_smul' a Q:=Subtype.ext ((lift n).toLinearMap.map_smul a Q.val)
theorem independent (n p:ℕ):Function.Injective (map n p):=by
  intro X Y e;apply Subtype.ext;apply sub_eq_zero.mp
  apply D4FluxAnyRankPencilIndependence.kernel (X.property.sub Y.property)
  rw [map_sub,sub_eq_zero];exact congrArg Subtype.val e
theorem source_dim (n p:ℕ):Module.finrank ℂ (Source n p)=(n+p).choose n := by
  unfold Source;rw [homogeneousSubmodule_eq_finsupp_supported]
  let S:Set (Fin (n+1)→₀ℕ):={e|e.degree=p}
  let e:Sym (Fin (n+1)) p≃S:=Sym.equivNatSum (Fin (n+1)) p
  letI:Fintype S:=Fintype.ofEquiv _ e
  change Module.finrank ℂ (AddMonoidAlgebra.supported ℂ ℂ S)=_
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R:=ℂ) (S:=ℂ) S).finrank_eq,Module.finrank_finsupp_self,
    ←Fintype.card_congr e,Sym.card_sym_eq_choose,Fintype.card_fin,show n+1+p-1=n+p by omega]
  simpa using (Nat.choose_symm (show n≤n+p by omega))
instance finite (n p:ℕ):FiniteDimensional ℂ (space n p):=
  FiniteDimensional.of_injective (D4FluxAnyRankWeylCoefficientSpace.transform n p)
    (D4FluxAnyRankWeylCoefficientSpace.injective n p)
theorem physical_dimension (n p:ℕ):Module.finrank ℂ (space n p)=(n+p).choose n:=by
  apply le_antisymm (upper n p);rw [←source_dim]
  exact LinearMap.finrank_le_finrank_of_injective (independent n p)
theorem bijective (n p:ℕ):Function.Bijective (map n p):=by
  letI:FiniteDimensional ℂ (Source n p):=FiniteDimensional.of_injective (map n p) (independent n p)
  exact ⟨independent n p,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((source_dim n p).trans (physical_dimension n p).symm)).mp (independent n p)⟩
def dictionary (n p:ℕ):Source n p≃ₗ[ℂ]space n p:=LinearEquiv.ofBijective (map n p) (bijective n p)
theorem all_operators {n p:ℕ} {F:D4FluxTwoFlavorColorLaw.P n}:law p F ↔
    ∃!Q:Source n p,lift n Q.val=F := by
  constructor
  · intro H;obtain ⟨Q,e⟩:=(bijective n p).surjective (⟨F,H⟩:space n p)
    refine ⟨Q,congrArg Subtype.val e,?_⟩
    intro W w;apply independent n p;exact Subtype.ext (w.trans (congrArg Subtype.val e).symm)
  · rintro ⟨Q,rfl,_⟩;exact homogeneous_law _ Q.property
end AdS4CFT3.D4FluxAnyRankTwoFlavorClassification
#print axioms AdS4CFT3.D4FluxAnyRankTwoFlavorClassification.all_operators
