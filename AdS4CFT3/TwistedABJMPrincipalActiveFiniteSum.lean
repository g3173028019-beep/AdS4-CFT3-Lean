import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
import AdS4CFT3.TwistedABJMUniformQuotientCount
import AdS4CFT3.TwistedABJMPrincipalAllGenusWeylLimit
/-! # The physical principal-angle active spectrum as a finite set
Use the genuine principal chemical angle subtype, hence balancing
and canonical physical half-fugacities are enforced. The finite
root coefficient set consists exactly of active quotient points.
The signed sum on this set is the original all-genus physical orbit
sum. Uniform cardinality holds on the entire principal angle domain,
not only near a chosen parameter point. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
abbrev PrincipalAnglePoint:={θ:Angles//principalAngles θ}
abbrev PrincipalActivePoint(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):=
  ActiveQuotientPoint N k τ (phaseFugacity θ.val)

def principalActiveFinset(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):Finset (CoeffPoint N):=
  letI:Fintype (PrincipalActivePoint N k τ θ):=@Fintype.ofFinite _
    (finite_active_quotient_spectrum N k τ (phaseFugacity θ.val))
  (univ:Finset (PrincipalActivePoint N k τ θ)).map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_principalActiveFinset {N k:ℕ}{τ:ℂ}{θ:PrincipalAnglePoint}{c:CoeffPoint N}:
    c∈principalActiveFinset N k τ θ↔ActiveQuotientVacuum k τ (phaseFugacity θ.val) c:=by
  letI:Fintype (PrincipalActivePoint N k τ θ):=@Fintype.ofFinite _
    (finite_active_quotient_spectrum N k τ (phaseFugacity θ.val))
  unfold principalActiveFinset
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp h
    exact a.property
  · intro h
    exact Finset.mem_map.mpr ⟨⟨c,h⟩,mem_univ _,rfl⟩

theorem principalActiveFinset_card(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):
    (principalActiveFinset N k τ θ).card≤(universalDegreeBox N k τ)^(2*N):=by
  letI:Fintype (PrincipalActivePoint N k τ θ):=@Fintype.ofFinite _
    (finite_active_quotient_spectrum N k τ (phaseFugacity θ.val))
  unfold principalActiveFinset
  rw [card_map,card_univ]
  exact uniform_active_quotient_cardinality N k τ (phaseFugacity θ.val)

def principalCoefficientWeight(g:ℕ)(n:Fin 4→ℤ)(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint)(c:CoeffPoint N):ℂ:=
  if A:ActiveQuotientVacuum k τ (phaseFugacity θ.val) c then
    quotientOrbitalWeight g n (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property)
      (principalHalfFugacity θ.val) (⟨c,A⟩:PrincipalActivePoint N k τ θ)
  else 0

theorem principalCoefficientWeight_eq_original(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))){N k:ℕ}{τ:ℂ}(θ:PrincipalAnglePoint)
    {z:CoeffPoint N}(V:ActiveOriginalVacuum k τ (phaseFugacity θ.val) z):
    principalCoefficientWeight g n N k τ θ (coefficientMap z)=
      rootRepresentativeWeight g n k τ (phaseFugacity θ.val) (principalHalfFugacity θ.val) z:=by
  let ny:=phaseFugacity_nonzero θ.val
  let B:=phaseFugacity_balanced θ.property
  let P:ActiveOriginalPoint N k τ (phaseFugacity θ.val):=⟨z,V⟩
  have A:=activeOriginal_to_quotient ny B P
  unfold principalCoefficientWeight
  rw [dif_pos A]
  let c:PrincipalActivePoint N k τ θ:=⟨coefficientMap z,A⟩
  let w:=activeQuotientRepresentative ny B c
  have E:coefficientMap w.val=coefficientMap z:=activeQuotientRepresentative_spec ny B c
  exact rootRepresentativeWeight_invariant g n Bn ny B _ 
    ((coefficientMap_equal_iff_Weyl w.property.1.1 w.property.1.2.1).mp E) w.property.1 V.1

def principalActiveIndex(g:ℕ)(n:Fin 4→ℤ)(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):ℂ:=
  ∑c∈principalActiveFinset N k τ θ,principalCoefficientWeight g n N k τ θ c

theorem principal_active_index_is_original(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(N k:ℕ)(τ:ℂ)(θ:PrincipalAnglePoint):
    principalActiveIndex g n N k τ θ=originalActiveAllGenusIndex g n Bn N k τ
      (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) (principalHalfFugacity θ.val):=by
  rw [original_active_all_genus_sum_is_quotient]
  unfold principalActiveIndex principalActiveFinset quotientActiveAllGenusIndex
  rw [sum_map]
  apply sum_congr rfl
  intro a ha
  simp only [Function.Embedding.coeFn_mk,principalCoefficientWeight,dif_pos a.property]

#print axioms principal_active_index_is_original
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
