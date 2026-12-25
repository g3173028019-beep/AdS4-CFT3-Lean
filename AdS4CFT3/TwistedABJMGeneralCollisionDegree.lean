import AdS4CFT3.TwistedABJMGeneralChiralEscapeLinks
/-! # Four-divisor collision graph and its oriented integer degree
Every singular link gives upper=F_a lower with
F=(Y_0,Y_1,Y_2⁻¹,Y_3⁻¹). Each such label raises the bipartite
degree by exactly one, while a backwards link lowers it by one.
For a general balanced chemical point F_0 F_1=F_2 F_3;
that monomial relation has degree zero, not a positive degree.
This is the underlying nonresonance mechanism for all escaping
regular families, independent of reciprocal flavor pairing. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def poleFactor(Y:Flavors)(a:Fin 4):ℂ:=if a.val<2 then Y a else (Y a)⁻¹
def exponentValue(Y:Flavors)(e:Fin 4→ℤ):ℂ:=∏a:Fin 4,poleFactor Y a^(e a)
def exponentDegree(e:Fin 4→ℤ):ℤ:=∑a:Fin 4,e a
def elementaryExponent(a:Fin 4):Fin 4→ℤ:=fun i=>if i=a then 1 else 0

theorem poleFactor_nonzero {Y:Flavors}(ny:∀a,Y a≠0)(a:Fin 4):poleFactor Y a≠0:=by
  unfold poleFactor;split_ifs <;>simp [ny]
theorem exponentValue_nonzero {Y:Flavors}(ny:∀a,Y a≠0)(e:Fin 4→ℤ):exponentValue Y e≠0:=
  prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (poleFactor_nonzero ny a))
@[simp] theorem exponentValue_zero(Y:Flavors):exponentValue Y 0=1:=by simp [exponentValue]
@[simp] theorem exponentDegree_zero:exponentDegree 0=0:=by simp [exponentDegree]
theorem exponentValue_add {Y:Flavors}(ny:∀a,Y a≠0)(p q:Fin 4→ℤ):
    exponentValue Y (p+q)=exponentValue Y p*exponentValue Y q:=by
  simp [exponentValue,Pi.add_apply,zpow_add₀ (poleFactor_nonzero ny _),prod_mul_distrib]
theorem exponentValue_neg(Y:Flavors)(p:Fin 4→ℤ):
    exponentValue Y (-p)=(exponentValue Y p)⁻¹:=by
  simp [exponentValue,zpow_neg,prod_inv_distrib]
theorem exponentValue_sub {Y:Flavors}(ny:∀a,Y a≠0)(p q:Fin 4→ℤ):
    exponentValue Y (p-q)=exponentValue Y p/exponentValue Y q:=by
  rw [sub_eq_add_neg,exponentValue_add ny,exponentValue_neg,div_eq_mul_inv]
theorem exponentDegree_add(p q:Fin 4→ℤ):exponentDegree (p+q)=exponentDegree p+exponentDegree q:=by
  simp [exponentDegree,Finset.sum_add_distrib]
theorem exponentDegree_neg(p:Fin 4→ℤ):exponentDegree (-p)= -exponentDegree p:=by
  simp [exponentDegree,Finset.sum_neg_distrib]
theorem exponentDegree_sub(p q:Fin 4→ℤ):exponentDegree (p-q)=exponentDegree p-exponentDegree q:=by
  rw [sub_eq_add_neg,exponentDegree_add,exponentDegree_neg,sub_eq_add_neg]
theorem elementary_value(Y:Flavors)(a:Fin 4):exponentValue Y (elementaryExponent a)=poleFactor Y a:=by
  unfold exponentValue elementaryExponent
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ h;simp [h]
  · simp
theorem elementary_degree(a:Fin 4):exponentDegree (elementaryExponent a)=1:=by
  simp [exponentDegree,elementaryExponent,Finset.sum_ite_eq']

theorem all_actual_divisors(Y:Flavors)(ny:∀a,Y a≠0)(x y:ℂ):
    ¬regularEdge Y x y↔∃a:Fin 4,y=poleFactor Y a*x:=by
  have n2(x y:ℂ):x-Y 2*y=0↔y=(Y 2)⁻¹*x:=by
    rw [sub_eq_zero];constructor
    · intro E;rw [E,←mul_assoc,inv_mul_cancel₀ (ny 2),one_mul]
    · intro E;rw [E,←mul_assoc,mul_inv_cancel₀ (ny 2),one_mul]
  have n3(x y:ℂ):x-Y 3*y=0↔y=(Y 3)⁻¹*x:=by
    rw [sub_eq_zero];constructor
    · intro E;rw [E,←mul_assoc,inv_mul_cancel₀ (ny 3),one_mul]
    · intro E;rw [E,←mul_assoc,mul_inv_cancel₀ (ny 3),one_mul]
  simp only [regularEdge,edgeNum,edgeDen,not_and_or,not_ne_iff,mul_eq_zero,n2,n3,sub_eq_zero,
    poleFactor]
  constructor
  · intro H;rcases H with (H|H)|H|H
    · exact ⟨2,by simpa using H⟩
    · exact ⟨3,by simpa using H⟩
    · exact ⟨0,by simpa using H.symm⟩
    · exact ⟨1,by simpa using H.symm⟩
  · rintro ⟨a,H⟩
    fin_cases a <;> norm_num at H <;> tauto

def vertexValue(ξ η:J→ℂ):J⊕J→ℂ:=Sum.elim ξ η
def nodeDegree:J⊕J→ℤ
  | .inl _=>0
  | .inr _=>1

def singularStep(Y:Flavors)(ξ η:J→ℂ):J⊕J→J⊕J→Prop
  | .inl i,.inr j=>∃a:Fin 4,η j=poleFactor Y a*ξ i
  | .inr j,.inl i=>∃a:Fin 4,η j=poleFactor Y a*ξ i
  | _,_=>False

theorem singularStep_exponent {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:singularStep Y ξ η v w):
    ∃e:Fin 4→ℤ,vertexValue ξ η w=vertexValue ξ η v*exponentValue Y e∧
      exponentDegree e=nodeDegree w-nodeDegree v:=by
  rcases v with i|j<;>rcases w with i'|j'
  · exact False.elim H
  · obtain ⟨a,E⟩:=H
    exact ⟨elementaryExponent a,by rw [elementary_value];change η j'=ξ i*poleFactor Y a;rw [E,mul_comm],
      by simp [elementary_degree,nodeDegree]⟩
  · obtain ⟨a,E⟩:=H
    refine ⟨-elementaryExponent a,?_,by simp [exponentDegree_neg,elementary_degree,nodeDegree]⟩
    rw [exponentValue_neg,elementary_value]
    change ξ i'=η j*(poleFactor Y a)⁻¹
    rw [E];field_simp [poleFactor_nonzero ny a]
  · exact False.elim H

theorem connected_exponent {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:Relation.EqvGen (singularStep Y ξ η) v w):
    ∃e:Fin 4→ℤ,vertexValue ξ η w=vertexValue ξ η v*exponentValue Y e∧
      exponentDegree e=nodeDegree w-nodeDegree v:=by
  induction H with
  | rel _ _ H=>exact singularStep_exponent ny H
  | refl v=>exact ⟨0,by simp,by simp⟩
  | symm a b H ih=>
    obtain ⟨e,E,D⟩:=ih
    refine ⟨-e,?_,by rw [exponentDegree_neg,D];ring⟩
    rw [exponentValue_neg,E,mul_assoc,mul_inv_cancel₀ (exponentValue_nonzero ny e),mul_one]
  | trans a b c H G ih ig=>
    obtain ⟨e,E,D⟩:=ih
    obtain ⟨f,Q,R⟩:=ig
    exact ⟨e+f,by rw [Q,E,exponentValue_add ny,mul_assoc],by rw [exponentDegree_add,D,R];ring⟩

def componentSetoid(Y:Flavors)(ξ η:J→ℂ):Setoid (J⊕J):=
  Relation.EqvGen.setoid (singularStep Y ξ η)
abbrev Component(Y:Flavors)(ξ η:J→ℂ):=Quotient (componentSetoid Y ξ η)
def component(Y:Flavors)(ξ η:J→ℂ)(v:J⊕J):Component Y ξ η:=
  Quotient.mk _ v

noncomputable instance (Y:Flavors)(ξ η:J→ℂ):Fintype (Component Y ξ η):=Fintype.ofFinite _
def activeLower(ξ:J→ℂ):Finset J:=univ.filter (fun i=>ξ i≠0)
def activeUpper(η:J→ℂ):Finset J:=univ.filter (fun j=>η j≠0)
def lowerComponent (Y:Flavors)(ξ η:J→ℂ)(c:Component Y ξ η):Finset J:=
  (activeLower ξ).filter (fun i=>component Y ξ η (.inl i)=c)
def upperComponent (Y:Flavors)(ξ η:J→ℂ)(c:Component Y ξ η):Finset J:=
  (activeUpper η).filter (fun j=>component Y ξ η (.inr j)=c)

theorem singular_pairs_same_component {Y:Flavors}{ξ η:J→ℂ}{i j:J}
    (H:∃a:Fin 4,η j=poleFactor Y a*ξ i):
    component Y ξ η (.inl i)=component Y ξ η (.inr j):=
  Quotient.sound (Relation.EqvGen.rel _ _ H)

theorem lower_component_nonzero {Y:Flavors}{ξ η:J→ℂ}{c:Component Y ξ η}{i:J}
    (H:i∈lowerComponent Y ξ η c):ξ i≠0:=(mem_filter.mp (mem_filter.mp H).1).2
theorem upper_component_nonzero {Y:Flavors}{ξ η:J→ℂ}{c:Component Y ξ η}{j:J}
    (H:j∈upperComponent Y ξ η c):η j≠0:=(mem_filter.mp (mem_filter.mp H).1).2

theorem component_lower_exterior {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η)
    {i j:J}(hi:i∈lowerComponent Y ξ η c)(hj:j∈univ\upperComponent Y ξ η c):
    regularEdge Y (ξ i) (η j):=by
  by_contra H
  obtain ⟨a,E⟩:=(all_actual_divisors Y ny _ _).mp H
  have NZ:η j≠0:=E ▸ mul_ne_zero (poleFactor_nonzero ny a) (lower_component_nonzero hi)
  have eq:component Y ξ η (.inr j)=c:=(singular_pairs_same_component ⟨a,E⟩).symm.trans (mem_filter.mp hi).2
  exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,NZ⟩,eq⟩)

theorem component_upper_exterior {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η)
    {i j:J}(hj:j∈upperComponent Y ξ η c)(hi:i∈univ\lowerComponent Y ξ η c):
    regularEdge Y (ξ i) (η j):=by
  by_contra H
  obtain ⟨a,E⟩:=(all_actual_divisors Y ny _ _).mp H
  have NZ:ξ i≠0:=by intro h;exact upper_component_nonzero hj (by rw [E,h,mul_zero])
  have eq:component Y ξ η (.inl i)=c:=(singular_pairs_same_component ⟨a,E⟩).trans (mem_filter.mp hj).2
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,NZ⟩,eq⟩)

#print axioms connected_exponent
#print axioms component_lower_exterior
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
