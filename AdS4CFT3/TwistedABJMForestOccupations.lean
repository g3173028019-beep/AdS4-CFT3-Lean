import AdS4CFT3.TwistedABJMForestPhysicalSeed
/-! # Finite occupation data of the common-parameter collision forests
At rank N every allowed odd species has half-length 0,…,N−1,
with k center labels. A forest is a finite subset of the 2Nk
species/center possibilities whose two physical color sums both
equal N. This supplies the complete finite combinatorial family
of admissible distinct-root forest seeds (not all Bethe vacua).
A stronger common 2N gap bound will ensure comparisons between
different forest partitions are noncolliding as well. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star.Forest
open Finset Complex

abbrev Species(N:ℕ):=Excess×Fin N
abbrev ColorSpecies(N k:ℕ):=Species N×Fin k

def speciesLower {N:ℕ}(s:Species N):ℕ:=match s.1 with
  | .left=>s.2.val+1
  | .right=>s.2.val
def speciesUpper {N:ℕ}(s:Species N):ℕ:=match s.1 with
  | .left=>s.2.val
  | .right=>s.2.val+1
def speciesExponent {N:ℕ}(s:Species N):ℤ:=match s.1 with
  | .left=>(s.2.val:ℤ)
  | .right=> -(s.2.val:ℤ)-1

theorem speciesExponent_injective(N:ℕ):Function.Injective (speciesExponent (N:=N)):=by
  rintro ⟨e,m⟩ ⟨f,n⟩ H
  cases e <;>cases f <;>simp [speciesExponent] at H
  · exact Prod.ext rfl (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext rfl (Fin.ext (by omega))

theorem speciesExponent_gap {N:ℕ}(s t:Species N):
    -(2*(N:ℤ))≤speciesExponent s-speciesExponent t∧speciesExponent s-speciesExponent t≤2*(N:ℤ):=by
  rcases s with ⟨e,m⟩
  rcases t with ⟨f,n⟩
  have M:=m.isLt;have K:=n.isLt
  cases e <;>cases f <;>simp [speciesExponent] <;>omega

abbrev Occupation(N k:ℕ):=Finset (ColorSpecies N k)
def rankLower {N k:ℕ}(O:Occupation N k):ℕ:=∑e∈O,speciesLower e.1
def rankUpper {N k:ℕ}(O:Occupation N k):ℕ:=∑e∈O,speciesUpper e.1
structure BalancedOccupation(N k:ℕ) where
  colors:Occupation N k
  lowTotal:rankLower colors=N
  highTotal:rankUpper colors=N

instance balancedOccupationFinite(N k:ℕ):Finite (BalancedOccupation N k):=
  Finite.of_injective (BalancedOccupation.colors (N:=N) (k:=k)) (by
    rintro ⟨s,a,b⟩ ⟨t,c,d⟩ H
    simp only at H
    subst t;rfl)
noncomputable instance balancedOccupationFintype(N k:ℕ):Fintype (BalancedOccupation N k):=
  Fintype.ofFinite _

namespace BalancedOccupation
variable {N k:ℕ}(O:BalancedOccupation N k)

abbrev Components:Type:={e:ColorSpecies N k//e∈O.colors}

def shape:Shape O.Components where
  halfLength c:=c.val.1.2.val
  excess c:=c.val.1.1

def center(c:O.Components):Fin k:=c.val.2

theorem shape_exponent(c:O.Components):O.shape.signedExponent c=speciesExponent c.val.1:=by
  cases E:c.val.1.1 <;>simp [shape,Shape.signedExponent,speciesExponent,E]
theorem shape_lowerSize(c:O.Components):O.shape.lowerSize c=speciesLower c.val.1:=by
  cases E:c.val.1.1 <;>simp [shape,Shape.lowerSize,speciesLower,E]
theorem shape_upperSize(c:O.Components):O.shape.upperSize c=speciesUpper c.val.1:=by
  cases E:c.val.1.1 <;>simp [shape,Shape.upperSize,speciesUpper,E]

theorem shape_lowerRank:O.shape.totalLower=N:=by
  unfold Shape.totalLower
  simp_rw [O.shape_lowerSize]
  exact (Finset.sum_coe_sort O.colors (fun e:ColorSpecies N k=>speciesLower e.1)).trans O.lowTotal
theorem shape_upperRank:O.shape.totalUpper=N:=by
  unfold Shape.totalUpper
  simp_rw [O.shape_upperSize]
  exact (Finset.sum_coe_sort O.colors (fun e:ColorSpecies N k=>speciesUpper e.1)).trans O.highTotal

def forestSeed(P:Parameters N k):ForestSeed P O.shape where
  lowerRank:=O.shape_lowerRank
  upperRank:=O.shape_upperRank
  center:=O.center
  differentSpecies:=by
    intro i j E H
    apply Subtype.ext
    apply Prod.ext
    · apply speciesExponent_injective N
      simpa only [O.shape_exponent] using E
    · exact H

theorem forestSeed_amplitude(P:Parameters N k)(i:O.Components):
    (O.forestSeed P).componentAmplitude i=P.amplitude (speciesExponent i.val.1) i.val.2:=by
  unfold ForestSeed.componentAmplitude
  rw [O.shape_exponent];rfl

end BalancedOccupation

def excessEquivBool:Excess≃Bool where
  toFun e:=match e with | .left=>false | .right=>true
  invFun b:=if b then .right else .left
  left_inv e:=by cases e <;>rfl
  right_inv b:=by cases b <;>rfl

theorem excess_card:Fintype.card Excess=2:=(Fintype.card_congr excessEquivBool).trans (by simp)
theorem colorSpecies_card(N k:ℕ):Fintype.card (ColorSpecies N k)=2*N*k:=by
  simp [ColorSpecies,Species,Fintype.card_prod,excess_card]

/-- At fixed k the entire candidate family of occupations grows
at most exponentially in N, not in N^(3/2). -/
theorem occupation_count(N k:ℕ):Fintype.card (Occupation N k)=2^(2*N*k):=by
  change Fintype.card (Finset (ColorSpecies N k))=2^(2*N*k)
  rw [Fintype.card_finset,colorSpecies_card]

theorem balanced_occupation_count_bound(N k:ℕ):
    Nat.card (BalancedOccupation N k)≤2^(2*N*k):=by
  have I:Function.Injective (BalancedOccupation.colors (N:=N) (k:=k)):=by
    rintro ⟨s,a,b⟩ ⟨t,c,d⟩ H
    simp only at H
    subst t;rfl

  rw [Nat.card_eq_fintype_card,←occupation_count N k]
  exact Fintype.card_le_of_injective _ I

namespace Parameters
variable {M k:ℕ}(P:Parameters M k)

def restrictRank {N:ℕ}(H:N≤M):Parameters N k where
  a:=P.a
  b:=P.b
  τ:=P.τ
  level:=P.level
  a_ne:=P.a_ne
  b_ne:=P.b_ne
  τ_ne:=P.τ_ne
  nonTorsion:=P.nonTorsion
  resonance:=fun d a b p=>P.resonance d a (b.trans H) p

theorem restrictRank_amplitude {N:ℕ}(H:N≤M)(e:ℤ)(i:Fin k):
    (P.restrictRank H).amplitude e i=P.amplitude e i:=rfl
theorem restrictRank_coordinate {N:ℕ}(H:N≤M)(R:ℂ)(p:ℤ):
    (P.restrictRank H).coordinate R p=P.coordinate R p:=rfl

end Parameters

#print axioms speciesExponent_injective
#print axioms balanced_occupation_count_bound
end AdS4CFT3.Twisted.CyclicSector.Star.Forest

