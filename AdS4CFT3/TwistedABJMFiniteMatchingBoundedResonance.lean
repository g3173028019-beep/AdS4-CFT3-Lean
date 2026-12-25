import AdS4CFT3.TwistedABJMBoundedEscapeResonance
import AdS4CFT3.TwistedABJMGenericPrincipalMonomialRigidity
/-! # Exact mixed-chirality matching obstruction in the finite-box chamber
A full perfect matching of singular links need not have one
chirality. Every actual directed lower-to-upper divisor contributes
one to the oriented exponent degree, independent of which one of
the four chemical letters is responsible. Thus multiplying a
matching gives a degree-N monomial with nonnegative integer exponents
bounded by N, and the unmodified global Cartan determinant imposes
the very same bounded resonance that already obstructs escape to
zero and infinity. On the existing finite-box nonresonant domain
this forbids all mixed or single-chirality complete singular
matchings, for arbitrary fixed topological fugacity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset

theorem matching_exponent_entry_bounds {ι:Type*}[Fintype ι](a:ι→Fin 4)(b:Fin 4):
    0≤(∑i:ι,elementaryExponent (a i)) b∧
      (∑i:ι,elementaryExponent (a i)) b≤(Fintype.card ι:ℤ):=by
  rw [Finset.sum_apply]
  have H(i:ι):0≤elementaryExponent (a i) b∧elementaryExponent (a i) b≤1:=by
    unfold elementaryExponent;split_ifs <;>omega
  constructor
  · exact Finset.sum_nonneg (fun i _=>(H i).1)
  · calc
      _≤∑i:ι,(1:ℤ):=Finset.sum_le_sum (fun i _=>(H i).2)
      _=_:=by simp

theorem original_finite_matching_forces_bounded_resonance {ι:Type*}[Fintype ι][Nonempty ι]
    {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}{ξ η:ι→ℂ}
    (nx:∀i,ξ i≠0)(σ:Equiv.Perm ι)
    (det:(∏i:ι,ξ i)^k=τ^(Fintype.card ι)*(∏j:ι,η j)^k)
    (matching:∀i,¬regularEdge Y (ξ i) (η (σ i))):
    boundedDegreeResonance Y τ k (Fintype.card ι):=by
  have each(i:ι):∃a:Fin 4,η (σ i)=poleFactor Y a*ξ i:=
    (all_actual_divisors Y ny _ _).mp (matching i)
  choose a H using each
  let e:Fin 4→ℤ:=∑i:ι,elementaryExponent (a i)
  have D:exponentDegree e=(Fintype.card ι:ℤ):=by
    rw [show exponentDegree e=∑i:ι,exponentDegree (elementaryExponent (a i)) from
      exponentDegree_sum _ _]
    simp [elementary_degree]
  have K:exponentValue Y e=∏i:ι,poleFactor Y (a i):=by
    rw [show exponentValue Y e=∏i:ι,exponentValue Y (elementaryExponent (a i)) from
      exponentValue_sum ny _ _]
    exact prod_congr rfl (fun i _=>elementary_value _ _)
  have V:(∏j:ι,η j)=exponentValue Y e*(∏i:ι,ξ i):=by
    rw [K,←Equiv.prod_comp σ η,←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>H i)
  rw [V,mul_pow,←mul_assoc] at det
  have nz:(∏i:ι,ξ i)^k≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _=>nx i))
  have E:τ^(Fintype.card ι)*exponentValue Y e^k=1:=by
    apply mul_right_cancel₀ nz
    simpa only [one_mul] using det.symm
  refine ⟨Fintype.card ι,Fintype.card_pos,le_rfl,e,D,?_,E⟩
  intro b
  obtain ⟨A,B⟩:=matching_exponent_entry_bounds a b
  have n:(1:ℤ)≤Fintype.card ι:=by exact_mod_cast Fintype.card_pos (α:=ι)
  change |(∑i:ι,elementaryExponent (a i)) b|≤4*(Fintype.card ι:ℤ)^2
  rw [abs_of_nonneg A]
  nlinarith

theorem finite_box_forbids_full_singular_matching {ι:Type*}[Fintype ι][Nonempty ι]
    {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}{ξ η:ι→ℂ}
    (NR:¬boundedDegreeResonance Y τ k (Fintype.card ι))
    (nx:∀i,ξ i≠0)(σ:Equiv.Perm ι)
    (det:(∏i:ι,ξ i)^k=τ^(Fintype.card ι)*(∏j:ι,η j)^k):
    ∃i,regularEdge Y (ξ i) (η (σ i)):=by
  by_contra! H
  exact NR (original_finite_matching_forces_bounded_resonance ny nx σ det H)

#print axioms original_finite_matching_forces_bounded_resonance
#print axioms finite_box_forbids_full_singular_matching
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
