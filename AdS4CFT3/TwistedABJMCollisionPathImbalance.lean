import AdS4CFT3.TwistedABJMCollisionLatticePaths
/-! # Every simple connected pole component has at most one-node imbalance
The exact reciprocal edge graph is an integer interval in alternating
lower/upper colors, not an arbitrary abstract graph. Its two node counts
differ by at most one. The genuine disconnected determinant balance from
the original Bethe equations excludes equality away from resonance.
Consequently every distinct-limit singular component is an odd
alternating chain and its common amplitude is fixed by a k-th power
equation (rather than an uncontrolled N-dependent exponent). -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]

def poleEvenSites {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J):Finset ℤ:=
  (poleLower a b ξ η root).image (fun i=>poleCoordinate na nb ξ η root (.inl i))
def poleOddSites {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J):Finset ℤ:=
  (poleUpper a b ξ η root).image (fun i=>poleCoordinate na nb ξ η root (.inr i))

theorem poleSites_partition {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J):
    poleSites na nb ξ η root=poleEvenSites na nb ξ η root∪poleOddSites na nb ξ η root:=by
  ext m;constructor
  · intro H
    obtain ⟨v,V,E⟩:=mem_image.mp H
    rcases v with i|j
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp V).2⟩,E⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp V).2⟩,E⟩))
  · intro H
    rcases mem_union.mp H with H|H
    · obtain ⟨i,I,E⟩:=mem_image.mp H
      exact mem_image.mpr ⟨.inl i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp I).2⟩,E⟩
    · obtain ⟨j,J',E⟩:=mem_image.mp H
      exact mem_image.mpr ⟨.inr j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp J').2⟩,E⟩

theorem lower_sites_even {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J){m:ℤ}
    (H:m∈poleEvenSites na nb ξ η root):∃e:ℤ,m=2*e:=by
  obtain ⟨i,I,E⟩:=mem_image.mp H
  exact ⟨poleExponent na nb ξ η root (.inl i),E.symm⟩
theorem upper_sites_odd {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J){m:ℤ}
    (H:m∈poleOddSites na nb ξ η root):∃e:ℤ,m=2*e-1:=by
  obtain ⟨i,I,E⟩:=mem_image.mp H
  exact ⟨poleExponent na nb ξ η root (.inr i),E.symm⟩

theorem lower_upper_site_cardinals {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)(root:J)
    (ix:Function.Injective ξ)(iy:Function.Injective η):
    (poleEvenSites na nb ξ η root).card=(poleLower a b ξ η root).card ∧
      (poleOddSites na nb ξ η root).card=(poleUpper a b ξ η root).card:=by
  have inj:=pole_coordinate_inj_on_component na nb ξ η root ix iy
  constructor
  · apply card_image_of_injOn;intro i hi j hj E
    exact Sum.inl.inj (inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 E)
  · apply card_image_of_injOn;intro i hi j hj E
    exact Sum.inr.inj (inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 E)

theorem integer_interval_bipartite_count {E O:Finset ℤ}{l u:ℤ}
    (cover:E∪O=Icc l u)(even:∀m∈E,∃p:ℤ,m=2*p)(odd:∀m∈O,∃p:ℤ,m=2*p-1):
    E.card≤O.card+1 ∧ O.card≤E.card+1:=by
  have left: E.image (fun m=>m+1)⊆insert (u+1) O:=by
    intro m H
    obtain ⟨v,V,E'⟩:=mem_image.mp H
    have I: v∈Icc l u:=by rw [←cover];exact mem_union.mpr (Or.inl V)
    have ⟨p,pE⟩:=even v V
    have hi:v≤u:=(mem_Icc.mp I).2
    have lo:l≤v:=(mem_Icc.mp I).1
    rcases hi.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl (by omega))
    · have C:m∈E∪O:=by rw [cover];exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_union.mp C with F|F
      · obtain ⟨q,Q⟩:=even m F;omega
      · exact mem_insert.mpr (Or.inr F)
  have right: O.image (fun m=>m+1)⊆insert (u+1) E:=by
    intro m H
    obtain ⟨v,V,E'⟩:=mem_image.mp H
    have I:v∈Icc l u:=by rw [←cover];exact mem_union.mpr (Or.inr V)
    have ⟨p,pE⟩:=odd v V
    have hi:v≤u:=(mem_Icc.mp I).2
    have lo:l≤v:=(mem_Icc.mp I).1
    rcases hi.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl (by omega))
    · have C:m∈E∪O:=by rw [cover];exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_union.mp C with F|F
      · exact mem_insert.mpr (Or.inr F)
      · obtain ⟨q,Q⟩:=odd m F;omega
  have shift:Function.Injective (fun m:ℤ=>m+1):=fun a b H=>by change a+1=b+1 at H;omega
  have c1:=card_le_card left
  have c2:=card_le_card right
  rw [card_image_of_injective E shift] at c1
  rw [card_image_of_injective O shift] at c2
  exact ⟨c1.trans (card_insert_le _ _),c2.trans (card_insert_le _ _)⟩

theorem simple_collision_component_at_most_one_imbalance {a b:ℂ}(na:a≠0)(nb:b≠0)(ξ η:J→ℂ)
    (root:J)(nr:ξ root≠0)(T:∀n:ℤ,(a/b)^n=1→n=0)(ix:Function.Injective ξ)(iy:Function.Injective η):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    L.card≤U.card+1 ∧ U.card≤L.card+1:=by
  obtain ⟨l,u,_,_,S⟩:=physical_component_sites_interval na nb ξ η root nr T
  have cover:=poleSites_partition na nb ξ η root
  rw [S] at cover
  have E:=integer_interval_bipartite_count cover.symm
    (fun m hm=>lower_sites_even na nb ξ η root hm)
    (fun m hm=>upper_sites_odd na nb ξ η root hm)
  obtain ⟨a,b⟩:=lower_upper_site_cardinals na nb ξ η root ix iy
  rw [a,b] at E
  exact E

theorem nonresonant_collision_chain_has_one_imbalance {a b τ:ℂ}(na:a≠0)(nb:b≠0)
    (k:ℕ)(ξ η:J→ℂ)(root:J)(nr:ξ root≠0)
    (T:∀n:ℤ,(a/b)^n=1→n=0)(ix:Function.Injective ξ)(iy:Function.Injective η)
    (R:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (det:let L:=poleLower a b ξ η root;let U:=poleUpper a b ξ η root
      (∏i∈L,(ξ i)^k)=τ^U.card*(∏j∈U,(η j)^k)):
    let L:=poleLower a b ξ η root
    let U:=poleUpper a b ξ η root
    L.card=U.card+1 ∨ U.card=L.card+1:=by
  intro L U
  have C:=simple_collision_component_at_most_one_imbalance na nb ξ η root nr T ix iy
  change L.card≤U.card+1 ∧ U.card≤L.card+1 at C
  have nonempty:L.Nonempty:=⟨root,mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩⟩
  have ne:L.card≠U.card:=by
    intro eq
    have pos:0<U.card:=eq ▸ card_pos.mpr nonempty
    have ub:U.card≤Fintype.card J:=card_le_univ U
    obtain ⟨m,H⟩:=balanced_pole_graph_requires_resonance na nb k ξ η root nr L U eq
      (fun i hi=>(mem_filter.mp hi).2) (fun j hj=>(mem_filter.mp hj).2) det
    exact R _ pos ub m H
  omega

#print axioms simple_collision_component_at_most_one_imbalance
#print axioms nonresonant_collision_chain_has_one_imbalance
end AdS4CFT3.Twisted.CyclicSector.Star

