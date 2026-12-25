import AdS4CFT3.TwistedABJMFiniteDegreePaths
import AdS4CFT3.TwistedABJMGeneralComponentDegree
/-! # A finite explicit exponent box for all normalized collision components
Choose the bounded simple-path exponents of each genuine component
relative to its representative. Balance cancels that representative
from the ratio of its full Cartan products. Adding the monomials
over all active components gives degree m and, coordinatewise,
|e_a|≤4N². Thus at fixed rank the original escape obstruction
involves finitely many integer labels, not a countably infinite
nonresonance assumption on the chemical chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem bounded_vector_sum_coordinate {I:Type*}(s:Finset I)(p:I→Fin 4→ℤ)(B:ℤ)
    (H:∀i∈s,∀a,|p i a|≤B)(a:Fin 4):|(∑i∈s,p i) a|≤(s.card:ℤ)*B:=by
  rw [Finset.sum_apply]
  calc
    _≤∑i∈s,|p i a|:=abs_sum_le_sum_abs _ _
    _≤∑i∈s,B:=sum_le_sum (fun i hi=>H i hi a)
    _=_:=by simp

theorem component_cartan_monomial_bounded {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η)
    (B:(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card):
    ∃e:Fin 4→ℤ,exponentDegree e=((upperComponent Y ξ η c).card:ℤ)∧
      (∏i∈lowerComponent Y ξ η c,ξ i)*exponentValue Y e=∏j∈upperComponent Y ξ η c,η j ∧
      ∀a,|e a|≤((lowerComponent Y ξ η c).card+(upperComponent Y ξ η c).card:ℕ)*(2*(Fintype.card J:ℤ)):=by
  let L:=lowerComponent Y ξ η c
  let U:=upperComponent Y ξ η c
  let base:=vertexValue ξ η c.out
  let h:=nodeDegree c.out
  let K:ℤ:=2*(Fintype.card J:ℤ)
  have P(i:J)(hi:i∈L):∃e:Fin 4→ℤ,ξ i=base*exponentValue Y e∧exponentDegree e=-h∧∀a,|e a|≤K:=by
    obtain ⟨e,E,D,H⟩:=connected_bounded_exponent ny (chosen_component_relation (mem_filter.mp hi).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D,H⟩
  have Q(j:J)(hj:j∈U):∃e:Fin 4→ℤ,η j=base*exponentValue Y e∧exponentDegree e=1-h∧∀a,|e a|≤K:=by
    obtain ⟨e,E,D,H⟩:=connected_bounded_exponent ny (chosen_component_relation (mem_filter.mp hj).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D,H⟩
  let p(i:J):Fin 4→ℤ:=if H:i∈L then (P i H).choose else 0
  let q(j:J):Fin 4→ℤ:=if H:j∈U then (Q j H).choose else 0
  have p_spec(i:J)(H:i∈L):ξ i=base*exponentValue Y (p i)∧exponentDegree (p i)=-h∧∀a,|p i a|≤K:=by
    simpa [p,H] using (P i H).choose_spec
  have q_spec(j:J)(H:j∈U):η j=base*exponentValue Y (q j)∧exponentDegree (q j)=1-h∧∀a,|q j a|≤K:=by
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
    rw [show (∑i∈L,exponentDegree (p i))=∑i∈L,-h from sum_congr rfl (fun i hi=>(p_spec i hi).2.1)]
    simp
  have udeg:exponentDegree C=(U.card:ℤ)*(1-h):=by
    unfold C;rw [exponentDegree_sum]
    rw [show (∑j∈U,exponentDegree (q j))=∑j∈U,(1-h) from sum_congr rfl (fun j hj=>(q_spec j hj).2.1)]
    simp <;>ring
  refine ⟨C-A,?_,?_,?_⟩
  · change exponentDegree (C-A)=(U.card:ℤ)
    rw [exponentDegree_sub,ldeg,udeg,show L.card=U.card from B];ring
  · change (∏i∈L,ξ i)*exponentValue Y (C-A)=∏j∈U,η j
    rw [lprod,uprod,exponentValue_sub ny,show L.card=U.card from B]
    field_simp [exponentValue_nonzero ny A]
  · intro a
    have left:|A a|≤(L.card:ℤ)*K:=bounded_vector_sum_coordinate L p K (fun i hi=>(p_spec i hi).2.2) a
    have right:|C a|≤(U.card:ℤ)*K:=bounded_vector_sum_coordinate U q K (fun j hj=>(q_spec j hj).2.2) a
    change |C a-A a|≤((L.card+U.card:ℕ):ℤ)*K
    rw [sub_eq_add_neg]
    calc
      _≤|C a|+|(-A a)|:=abs_add_le _ _
      _≤(U.card:ℤ)*K+(L.card:ℤ)*K:=by rw [abs_neg];exact add_le_add right left
      _=_:=by push_cast;ring

theorem global_scale_monomial_bounded {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)
    (B:∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card):
    ∃e:Fin 4→ℤ,exponentDegree e=((activeUpper η).card:ℤ)∧
      (∏i∈activeLower ξ,ξ i)*exponentValue Y e=∏j∈activeUpper η,η j ∧
      ∀a,|e a|≤4*(Fintype.card J:ℤ)^2:=by
  choose e D E C using fun c=>component_cartan_monomial_bounded ny ξ η c (B c)
  refine ⟨∑c,e c,?_,?_,?_⟩
  · rw [exponentDegree_sum];simp_rw [D];exact_mod_cast upper_component_card Y ξ η
  · rw [exponentValue_sum ny,←lower_component_product Y ξ η,←upper_component_product Y ξ η,←prod_mul_distrib]
    exact prod_congr rfl (fun c _=>E c)
  · intro a
    rw [Finset.sum_apply]
    have L:(∑c:Component Y ξ η,((lowerComponent Y ξ η c).card:ℤ))=((activeLower ξ).card:ℤ):=by
      exact_mod_cast lower_component_card Y ξ η
    have U:(∑c:Component Y ξ η,((upperComponent Y ξ η c).card:ℤ))=((activeUpper η).card:ℤ):=by
      exact_mod_cast upper_component_card Y ξ η
    have LC:((activeLower ξ).card:ℤ)≤(Fintype.card J:ℤ):=by exact_mod_cast card_le_univ (s:=activeLower ξ)
    have UC:((activeUpper η).card:ℤ)≤(Fintype.card J:ℤ):=by exact_mod_cast card_le_univ (s:=activeUpper η)
    calc
      _≤∑c:Component Y ξ η,|e c a|:=abs_sum_le_sum_abs _ _
      _≤∑c:Component Y ξ η,
          ((lowerComponent Y ξ η c).card+(upperComponent Y ξ η c).card:ℕ)*(2*(Fintype.card J:ℤ)):=
        sum_le_sum (fun c _=>C c a)
      _=(((activeLower ξ).card:ℤ)+((activeUpper η).card:ℤ))*(2*(Fintype.card J:ℤ)):=by
        push_cast
        rw [←sum_mul,sum_add_distrib,L,U]
      _≤((Fintype.card J:ℤ)+(Fintype.card J:ℤ))*(2*(Fintype.card J:ℤ)):=
        mul_le_mul_of_nonneg_right (add_le_add LC UC) (by positivity)
      _=_:=by ring

#print axioms global_scale_monomial_bounded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
