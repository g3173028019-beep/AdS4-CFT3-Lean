import AdS4CFT3.TwistedABJMQuotientWeylOrbits
import AdS4CFT3.TwistedABJMRegularQuotientRootOpennessCore
import Mathlib.Data.Fintype.Fin
/-! # The genuine symmetric coefficient chart identifies all Weyl orbits

The earlier equivalence of the coefficient chart and Weyl
permutation classes had a distinct-root premise, adequate for
active Bethe vacua but not for algebraic boundary analysis.
Characteristic equality gives complete root multiset equality,
including multiplicity. Counts of the fibers at each value are
equal, hence actual finite fiber equivalences can be assembled
into a permutation (without choosing a potentially noninjective
root matching). Thus the coefficient map identifies precisely
Weyl classes also on nonreduced or repeated-root strata, in
arbitrary finite rank. This is an algebraic statement; such a
boundary class still need not be an active physical vacuum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {N:ℕ}

theorem characteristic_equal_fiber_card {x y:Fin N→ℂ}(E:characteristic x=characteristic y)(v:ℂ):
    Fintype.card {i:Fin N//x i=v}=Fintype.card {j:Fin N//y j=v}:=by
  have H:=congrArg Polynomial.roots E
  rw [characteristic_roots_complete_multiset,characteristic_roots_complete_multiset] at H
  have T:=congrArg (Multiset.count v) H
  rw [Multiset.coe_count,Multiset.coe_count,List.count_ofFn,List.count_ofFn] at T
  simpa only [Fintype.card_subtype] using T

theorem same_characteristic_yields_multiplicity_permutation {x y:Fin N→ℂ}(E:characteristic x=characteristic y):
    ∃e:Equiv.Perm (Fin N),x=y∘e:=by
  let f(v:ℂ):{i:Fin N//x i=v}≃{j:Fin N//y j=v}:=
    Fintype.equivOfCardEq (characteristic_equal_fiber_card E v)
  let e:=Equiv.ofFiberEquiv f
  exact ⟨e,funext (fun i=>(Equiv.ofFiberEquiv_map f i).symm)⟩

theorem coefficientMap_equal_iff_Weyl_all_multiplicities {z w:CoeffPoint N}:
    coefficientMap z=coefficientMap w↔WeylEquivalent z w:=by
  constructor
  · intro E
    have L:characteristic (lowerTuple z)=characteristic (lowerTuple w):=by
      rw [←coefficientMap_lower_characteristic z,←coefficientMap_lower_characteristic w,E]
    have U:characteristic (upperTuple z)=characteristic (upperTuple w):=by
      rw [←coefficientMap_upper_characteristic z,←coefficientMap_upper_characteristic w,E]
    obtain ⟨ex,hex⟩:=same_characteristic_yields_multiplicity_permutation L
    obtain ⟨ey,hey⟩:=same_characteristic_yields_multiplicity_permutation U
    exact ⟨ex,ey,hex,hey⟩
  · exact coefficientMap_permutation_invariant

theorem all_quotient_coefficient_fibers_regular_invariant {Y:Flavors}{z w:CoeffPoint N}
    (E:coefficientMap z=coefficientMap w):
    configurationRegular Y (lowerTuple z) (upperTuple z)↔configurationRegular Y (lowerTuple w) (upperTuple w):=by
  obtain ⟨ex,ey,X,Z⟩:=(coefficientMap_equal_iff_Weyl_all_multiplicities).mp E
  rw [X,Z]
  constructor
  · intro R
    refine ⟨?_,?_,?_⟩
    · intro i
      simpa using R.1 (ex.symm i)
    · intro j
      simpa using R.2.1 (ey.symm j)
    · intro i j
      simpa using R.2.2 (ex.symm i) (ey.symm j)
  · intro R
    refine ⟨fun i=>R.1 (ex i),fun j=>R.2.1 (ey j),fun i j=>R.2.2 (ex i) (ey j)⟩

#print axioms same_characteristic_yields_multiplicity_permutation
#print axioms coefficientMap_equal_iff_Weyl_all_multiplicities
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
