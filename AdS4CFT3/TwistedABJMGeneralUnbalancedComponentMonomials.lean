import AdS4CFT3.TwistedABJMBoundedComponentDegree
import AdS4CFT3.TwistedABJMGeneralFiniteComponentDeterminant
/-! # Unbalanced finite component amplitude equation with bounded true exponents

Choose each actual divisor component representative as its
complex amplitude. Bounded genuine path exponents express
the two Cartan products separately, without canceling the
common amplitude as in the balanced-only theorem. The
difference of the powers is exactly the node rank imbalance.
Inserting the original finite component determinant gives
the coupled scalar amplitude equation, with the true exterior
matter products. This is valid also for equal-node multiplicity
and singleton components, not a claim those reduced equations
suffice to lift an arbitrary limiting configuration. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {J:Type*}[Fintype J][DecidableEq J]

structure GeneralComponentCartanData(Y:Flavors)(ξ η:J→ℂ)(c:Component Y ξ η) where
  lowerExponent:Fin 4→ℤ
  upperExponent:Fin 4→ℤ
  lowerProduct:
    (∏i∈lowerComponent Y ξ η c,ξ i)=
      (vertexValue ξ η c.out)^(lowerComponent Y ξ η c).card*exponentValue Y lowerExponent
  upperProduct:
    (∏j∈upperComponent Y ξ η c,η j)=
      (vertexValue ξ η c.out)^(upperComponent Y ξ η c).card*exponentValue Y upperExponent
  lowerDegree:exponentDegree lowerExponent=((lowerComponent Y ξ η c).card:ℤ)*(-nodeDegree c.out)
  upperDegree:exponentDegree upperExponent=((upperComponent Y ξ η c).card:ℤ)*(1-nodeDegree c.out)
  lowerBound:∀a,|lowerExponent a|≤((lowerComponent Y ξ η c).card:ℤ)*(2*(Fintype.card J:ℤ))
  upperBound:∀a,|upperExponent a|≤((upperComponent Y ξ η c).card:ℤ)*(2*(Fintype.card J:ℤ))

def actual_general_component_cartan_data
    {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η):
    GeneralComponentCartanData Y ξ η c:=by
  let L:=lowerComponent Y ξ η c
  let U:=upperComponent Y ξ η c
  let base:=vertexValue ξ η c.out
  let h:=nodeDegree c.out
  let K:ℤ:=2*(Fintype.card J:ℤ)
  have P(i:J)(hi:i∈L):∃e:Fin 4→ℤ,ξ i=base*exponentValue Y e∧exponentDegree e=-h∧∀a,|e a|≤K:=by
    obtain ⟨e,E,D,B⟩:=connected_bounded_exponent ny (chosen_component_relation (mem_filter.mp hi).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D,B⟩
  have Q(j:J)(hj:j∈U):∃e:Fin 4→ℤ,η j=base*exponentValue Y e∧exponentDegree e=1-h∧∀a,|e a|≤K:=by
    obtain ⟨e,E,D,B⟩:=connected_bounded_exponent ny (chosen_component_relation (mem_filter.mp hj).2)
    exact ⟨e,E,by simpa [nodeDegree,h] using D,B⟩
  let p(i:J):Fin 4→ℤ:=if H:i∈L then (P i H).choose else 0
  let q(j:J):Fin 4→ℤ:=if H:j∈U then (Q j H).choose else 0
  have p_spec(i:J)(H:i∈L):ξ i=base*exponentValue Y (p i)∧exponentDegree (p i)=-h∧∀a,|p i a|≤K:=by
    simpa [p,H] using (P i H).choose_spec
  have q_spec(j:J)(H:j∈U):η j=base*exponentValue Y (q j)∧exponentDegree (q j)=1-h∧∀a,|q j a|≤K:=by
    simpa [q,H] using (Q j H).choose_spec
  refine ⟨∑i∈L,p i,∑j∈U,q j,?_,?_,?_,?_,?_,?_⟩
  · change (∏i∈L,ξ i)=base^L.card*exponentValue Y (∑i∈L,p i)
    rw [show (∏i∈L,ξ i)=∏i∈L,base*exponentValue Y (p i) from
      prod_congr rfl (fun i hi=>(p_spec i hi).1)]
    rw [prod_mul_distrib,prod_const,←exponentValue_sum ny]
  · change (∏j∈U,η j)=base^U.card*exponentValue Y (∑j∈U,q j)
    rw [show (∏j∈U,η j)=∏j∈U,base*exponentValue Y (q j) from
      prod_congr rfl (fun j hj=>(q_spec j hj).1)]
    rw [prod_mul_distrib,prod_const,←exponentValue_sum ny]
  · change exponentDegree (∑i∈L,p i)=(L.card:ℤ)*(-h)
    rw [exponentDegree_sum]
    rw [show (∑i∈L,exponentDegree (p i))=∑i∈L,-h from
      sum_congr rfl (fun i hi=>(p_spec i hi).2.1)]
    simp
  · change exponentDegree (∑j∈U,q j)=(U.card:ℤ)*(1-h)
    rw [exponentDegree_sum]
    rw [show (∑j∈U,exponentDegree (q j))=∑j∈U,(1-h) from
      sum_congr rfl (fun j hj=>(q_spec j hj).2.1)]
    simp <;>ring
  · intro a;exact bounded_vector_sum_coordinate L p K (fun i hi=>(p_spec i hi).2.2) a
  · intro a;exact bounded_vector_sum_coordinate U q K (fun j hj=>(q_spec j hj).2.2) a

theorem GeneralComponentCartanData.det_amplitude
    {Y:Flavors}{ξ η:J→ℂ}{c:Component Y ξ η}(M:GeneralComponentCartanData Y ξ η c)
    {k:ℕ}{τ:ℂ}
    (D:let L:=lowerComponent Y ξ η c
      let U:=upperComponent Y ξ η c
      (∏i∈L,(ξ i)^k)*finiteHomogeneousLower Y ξ η L U=
        τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y ξ η L U):
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    let a:=vertexValue ξ η c.out
    a^(L.card*k)*(exponentValue Y M.lowerExponent)^k*finiteHomogeneousLower Y ξ η L U=
      τ^U.card*(a^(U.card*k)*(exponentValue Y M.upperExponent)^k)*finiteHomogeneousUpper Y ξ η L U:=by
  dsimp only at D ⊢
  rw [prod_pow,prod_pow,M.lowerProduct,M.upperProduct,mul_pow,mul_pow,←pow_mul,←pow_mul] at D
  exact D

#print axioms actual_general_component_cartan_data
#print axioms GeneralComponentCartanData.det_amplitude
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
