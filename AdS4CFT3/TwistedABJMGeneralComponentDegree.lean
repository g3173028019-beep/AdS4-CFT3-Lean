import AdS4CFT3.TwistedABJMGeneralCollisionDegree
/-! # Product degree over every actual collision component
For each balanced singular component the common arbitrary limiting
root amplitude cancels from the ratio of its two Cartan products.
The remaining monomial in the four divisor labels has integer
total degree equal to that component's rank. Multiplication over
the full nonzero scale then adds these degrees, without imposing
that the intercomponent scattering be one. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem exponentValue_sum {Y:Flavors}(ny:∀a,Y a≠0){I:Type*}(s:Finset I)(p:I→Fin 4→ℤ):
    exponentValue Y (∑i∈s,p i)=∏i∈s,exponentValue Y (p i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s h ih=>rw [sum_insert h,exponentValue_add ny,ih,prod_insert h]
theorem exponentDegree_sum {I:Type*}(s:Finset I)(p:I→Fin 4→ℤ):
    exponentDegree (∑i∈s,p i)=∑i∈s,exponentDegree (p i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s h ih=>rw [sum_insert h,exponentDegree_add,ih,sum_insert h]

theorem chosen_component_relation {Y:Flavors}{ξ η:J→ℂ}{c:Component Y ξ η}{v:J⊕J}
    (H:component Y ξ η v=c):
    Relation.EqvGen (singularStep Y ξ η) c.out v:=by
  exact @Quotient.exact _ (componentSetoid Y ξ η) c.out v (c.out_eq.trans H.symm)

theorem component_cartan_monomial {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η)
    (B:(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card):
    ∃e:Fin 4→ℤ,exponentDegree e=((upperComponent Y ξ η c).card:ℤ)∧
      (∏i∈lowerComponent Y ξ η c,ξ i)*exponentValue Y e=∏j∈upperComponent Y ξ η c,η j:=by
  let L:=lowerComponent Y ξ η c
  let U:=upperComponent Y ξ η c
  let base:=vertexValue ξ η c.out
  let h:=nodeDegree c.out
  have P(i:J)(hi:i∈L):∃e:Fin 4→ℤ,ξ i=base*exponentValue Y e∧exponentDegree e=-h:=by
    obtain ⟨e,E,D⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hi).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D⟩
  have Q(j:J)(hj:j∈U):∃e:Fin 4→ℤ,η j=base*exponentValue Y e∧exponentDegree e=1-h:=by
    obtain ⟨e,E,D⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hj).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D⟩
  let p(i:J):Fin 4→ℤ:=if H:i∈L then (P i H).choose else 0
  let q(j:J):Fin 4→ℤ:=if H:j∈U then (Q j H).choose else 0
  have p_spec(i:J)(H:i∈L):ξ i=base*exponentValue Y (p i)∧exponentDegree (p i)=-h:=by
    simpa [p,H] using (P i H).choose_spec
  have q_spec(j:J)(H:j∈U):η j=base*exponentValue Y (q j)∧exponentDegree (q j)=1-h:=by
    simpa [q,H] using (Q j H).choose_spec
  let A:=∑i∈L,p i
  let C:=∑j∈U,q j
  have lprod:(∏i∈L,ξ i)=base^L.card*exponentValue Y A:=by
    rw [show (∏i∈L,ξ i)=∏i∈L,base*exponentValue Y (p i) from
      prod_congr rfl (fun i hi=>(p_spec i hi).1)]
    rw [prod_mul_distrib,prod_const,←exponentValue_sum ny]
  have uprod:(∏j∈U,η j)=base^U.card*exponentValue Y C:=by
    rw [show (∏j∈U,η j)=∏j∈U,base*exponentValue Y (q j) from
      prod_congr rfl (fun j hj=>(q_spec j hj).1)]
    rw [prod_mul_distrib,prod_const,←exponentValue_sum ny]
  have ldeg:exponentDegree A=(L.card:ℤ)*(-h):=by
    unfold A;rw [exponentDegree_sum]
    rw [show (∑i∈L,exponentDegree (p i))=∑i∈L,-h from sum_congr rfl (fun i hi=>(p_spec i hi).2)]
    simp
  have udeg:exponentDegree C=(U.card:ℤ)*(1-h):=by
    unfold C;rw [exponentDegree_sum]
    rw [show (∑j∈U,exponentDegree (q j))=∑j∈U,(1-h) from sum_congr rfl (fun j hj=>(q_spec j hj).2)]
    simp <;> ring
  refine ⟨C-A,?_,?_⟩
  · change exponentDegree (C-A)=(U.card:ℤ)
    rw [exponentDegree_sub,ldeg,udeg,show L.card=U.card from B];ring
  · change (∏i∈L,ξ i)*exponentValue Y (C-A)=∏j∈U,η j
    rw [lprod,uprod,exponentValue_sub ny,show L.card=U.card from B]
    field_simp [exponentValue_nonzero ny A]

theorem lower_component_product (Y:Flavors)(ξ η:J→ℂ):
    (∏c:Component Y ξ η,∏i∈lowerComponent Y ξ η c,ξ i)=∏i∈activeLower ξ,ξ i:=by
  unfold lowerComponent
  exact prod_fiberwise (activeLower ξ) (fun i=>component Y ξ η (.inl i)) ξ

theorem upper_component_product (Y:Flavors)(ξ η:J→ℂ):
    (∏c:Component Y ξ η,∏j∈upperComponent Y ξ η c,η j)=∏j∈activeUpper η,η j:=by
  unfold upperComponent
  exact prod_fiberwise (activeUpper η) (fun j=>component Y ξ η (.inr j)) η

theorem upper_component_card (Y:Flavors)(ξ η:J→ℂ):
    (∑c:Component Y ξ η,(upperComponent Y ξ η c).card)=(activeUpper η).card:=by
  simpa [upperComponent] using
    (sum_fiberwise (activeUpper η) (fun j=>component Y ξ η (.inr j)) (fun _=>1: J→ℕ))

theorem lower_component_card (Y:Flavors)(ξ η:J→ℂ):
    (∑c:Component Y ξ η,(lowerComponent Y ξ η c).card)=(activeLower ξ).card:=by
  simpa [lowerComponent] using
    (sum_fiberwise (activeLower ξ) (fun i=>component Y ξ η (.inl i)) (fun _=>1: J→ℕ))

theorem global_scale_monomial {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)
    (B:∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card):
    ∃e:Fin 4→ℤ,exponentDegree e=((activeUpper η).card:ℤ)∧
      (∏i∈activeLower ξ,ξ i)*exponentValue Y e=∏j∈activeUpper η,η j:=by
  choose e D E using fun c=>component_cartan_monomial ny ξ η c (B c)
  refine ⟨∑c,e c,?_,?_⟩
  · rw [exponentDegree_sum]
    simp_rw [D]
    exact_mod_cast upper_component_card Y ξ η
  · rw [exponentValue_sum ny,←lower_component_product Y ξ η,←upper_component_product Y ξ η,←prod_mul_distrib]
    exact prod_congr rfl (fun c _=>E c)

#print axioms global_scale_monomial
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
