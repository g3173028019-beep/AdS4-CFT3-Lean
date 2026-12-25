import AdS4CFT3.TwistedABJMGeneralCollisionDegree
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-! # Finite-rank degree labels can be chosen with bounded integer winding
Previously the general noncompactness obstruction used an arbitrary
integer divisor monomial. At finite rank every connected component
of the actual collision graph has a simple path of length less
than the number of gauge vertices. Choosing such a path gives
bounded exponent windings, independent of the physical fugacities
and of all rates of material or Weyl collisions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def singularGraph(Y:Flavors)(ξ η:J→ℂ):SimpleGraph (J⊕J) where
  Adj:=singularStep Y ξ η
  symm:=⟨by intro v w;cases v<;>cases w<;>exact id⟩
  loopless:=⟨by intro v;cases v<;>exact id⟩

theorem singularStep_bounded_exponent {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:singularStep Y ξ η v w):
    ∃e:Fin 4→ℤ,vertexValue ξ η w=vertexValue ξ η v*exponentValue Y e∧
      exponentDegree e=nodeDegree w-nodeDegree v∧∀a,|e a|≤1:=by
  have B(a b:Fin 4):|elementaryExponent a b|≤1:=by unfold elementaryExponent;split_ifs <;>norm_num
  rcases v with i|j<;>rcases w with i'|j'
  · exact False.elim H
  · obtain ⟨a,E⟩:=H
    refine ⟨elementaryExponent a,?_,by simp [elementary_degree,nodeDegree],B a⟩
    rw [elementary_value];change η j'=ξ i*poleFactor Y a;rw [E,mul_comm]
  · obtain ⟨a,E⟩:=H
    refine ⟨-elementaryExponent a,?_,by simp [exponentDegree_neg,elementary_degree,nodeDegree],?_⟩
    · rw [exponentValue_neg,elementary_value]
      change ξ i'=η j*(poleFactor Y a)⁻¹
      rw [E];field_simp [poleFactor_nonzero ny a]
    · intro b;simpa using B a b
  · exact False.elim H

theorem singularGraph_reachable {Y:Flavors}{ξ η:J→ℂ}{v w:J⊕J}
    (H:Relation.EqvGen (singularStep Y ξ η) v w):
    (singularGraph Y ξ η).Reachable v w:=by
  induction H with
  | rel a b H=>exact SimpleGraph.Adj.reachable H
  | refl a=>exact SimpleGraph.Reachable.rfl
  | symm a b H ih=>exact ih.symm
  | trans a b c H G ih ig=>exact ih.trans ig

theorem walk_bounded_exponent {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (p:(singularGraph Y ξ η).Walk v w):
    ∃e:Fin 4→ℤ,vertexValue ξ η w=vertexValue ξ η v*exponentValue Y e∧
      exponentDegree e=nodeDegree w-nodeDegree v∧∀a,|e a|≤(p.length:ℤ):=by
  induction p with
  | nil=>exact ⟨0,by simp,by simp,fun _=>by simp⟩
  | @cons a b c h p ih=>
    obtain ⟨e,E,D,B⟩:=singularStep_bounded_exponent ny h
    obtain ⟨f,Q,R,G⟩:=ih
    refine ⟨e+f,by rw [Q,E,exponentValue_add ny,mul_assoc],by rw [exponentDegree_add,D,R];ring,?_⟩
    intro i
    simp only [Pi.add_apply,SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith [B i,G i])

theorem connected_bounded_exponent {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:Relation.EqvGen (singularStep Y ξ η) v w):
    ∃e:Fin 4→ℤ,vertexValue ξ η w=vertexValue ξ η v*exponentValue Y e∧
      exponentDegree e=nodeDegree w-nodeDegree v∧∀a,|e a|≤2*(Fintype.card J:ℤ):=by
  have G:=singularGraph_reachable H
  obtain ⟨p,path⟩:=G.exists_isPath
  obtain ⟨e,E,D,B⟩:=walk_bounded_exponent ny p
  have L:p.length<Nat.card (J⊕J):=path.length_lt_natCard
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at L
  have bound:(p.length:ℤ)≤2*(Fintype.card J:ℤ):=by omega
  exact ⟨e,E,D,fun a=>(B a).trans bound⟩

#print axioms connected_bounded_exponent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
