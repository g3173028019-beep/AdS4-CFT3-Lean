import AdS4CFT3.TwistedABJMActualOffRingMatter
import AdS4CFT3.TwistedABJMRankThreeHalfTurnPairedFlavorCubic
/-! On the genuine complementary split half-turn source the actual
M(-r)=M(r)^-1. This kills the idea of padding a fixed finite negative
root block by arbitrarily many transparent antipodal color pairs.
First prove the original full row product reduces *exactly* to the
specified non-paired seed, with no assumed Weyl sparsification. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

structure ActualTransparentPairInventory (w:J→ℂ) where
  seed : Finset J
  first : Finset J
  second : Finset J
  cover : seed ∪ (first ∪ second)=univ
  seed_disjoint : Disjoint seed (first ∪ second)
  pair_disjoint : Disjoint first second
  partner : first≃second
  opposite : ∀i:first,w (partner i).val= -w i.val

theorem actual_transparent_pair_matter_neg (lo:Bool){p q:ℂ}(hp:p≠0)(hq:q≠0)(a w:ℂ):
    actualRingMatter lo (halfTurnFlavor p q) a (-w)=(actualRingMatter lo (halfTurnFlavor p q) a w)⁻¹:=by
  cases lo with
  | false=>
    change matter (halfTurnFlavor p q) (a/(-w))=(matter (halfTurnFlavor p q) (a/w))⁻¹
    rw [div_neg]
    exact half_turn_flavor_matter_neg hp hq _
  | true=>
    change matter (halfTurnFlavor p q) ((-w)/a)=(matter (halfTurnFlavor p q) (w/a))⁻¹
    rw [neg_div]
    exact half_turn_flavor_matter_neg hp hq _

theorem actual_transparent_seed_matter_product (lo:Bool){p q:ℂ}(hp:p≠0)(hq:q≠0)(a:ℂ)
    (w:J→ℂ)(P:ActualTransparentPairInventory w)
    (R:∀j,regular (halfTurnFlavor p q) (actualRingRatio lo a (w j))):
    (∏j:J,actualRingMatter lo (halfTurnFlavor p q) a (w j))=
      ∏j∈P.seed,actualRingMatter lo (halfTurnFlavor p q) a (w j):=by
  let f(j:J):ℂ:=actualRingMatter lo (halfTurnFlavor p q) a (w j)
  have N:∀j,f j≠0:=fun j=>torus_matter_nz _ _ (R j) (half_turn_flavor_nonzero hp hq)
  have E:(∏j∈P.second,f j)=∏j∈P.first,(f j)⁻¹:=by
    rw [←prod_coe_sort P.second f,←prod_coe_sort P.first (fun j=>(f j)⁻¹),←Equiv.prod_comp P.partner (fun j:P.second=>f j.val)]
    apply prod_congr rfl;intro i _
    change actualRingMatter lo (halfTurnFlavor p q) a (w (P.partner i).val)=(actualRingMatter lo (halfTurnFlavor p q) a (w i.val))⁻¹
    rw [P.opposite]
    exact actual_transparent_pair_matter_neg lo hp hq _ _
  change (∏j:J,f j)=∏j∈P.seed,f j
  rw [←P.cover,prod_union P.seed_disjoint,prod_union P.pair_disjoint,E,←prod_mul_distrib]
  simp [N]

#print axioms actual_transparent_seed_matter_product
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
