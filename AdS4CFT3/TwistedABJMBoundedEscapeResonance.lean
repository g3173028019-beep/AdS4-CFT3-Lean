import AdS4CFT3.TwistedABJMGeneralEscapeResonance
import AdS4CFT3.TwistedABJMBoundedComponentDegree
/-! # Bounded-index noncompact resonance of the actual four-flavor rows
The normalized active scale has equal node counts, exact Cartan
product conservation, and equal counts in each true divisor-graph
component. These physical data, combined with bounded simple-path
labels, force a noncompact resonance in a finite integer box of
size controlled explicitly by N. This sharpens the earlier
unrestricted degree resonance without changing the original BAE. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

structure NormalizedScaleData (Y:Flavors)(τ:ℂ)(k:ℕ)(ξ η:J→ℂ):Prop where
  componentBalanced:∀c:Component Y ξ η,(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card
  activeBalanced:(activeLower ξ).card=(activeUpper η).card
  determinant:(∏i∈activeLower ξ,ξ i)^k=τ^(activeUpper η).card*(∏j∈activeUpper η,η j)^k

def boundedDegreeResonance(Y:Flavors)(τ:ℂ)(k N:ℕ):Prop:=
  ∃m:ℕ,0<m∧m≤N∧∃e:Fin 4→ℤ,exponentDegree e=(m:ℤ)∧
    (∀a,|e a|≤4*(N:ℤ)^2)∧τ^m*(exponentValue Y e)^k=1

theorem bounded_resonance_is_resonance {Y:Flavors}{τ:ℂ}{k N:ℕ}:
    boundedDegreeResonance Y τ k N→degreeResonance Y τ k N:=by
  rintro ⟨m,mp,bd,e,D,B,R⟩
  exact ⟨m,mp,bd,e,D,R⟩

theorem normalized_general_scale_data(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y X Z:ι→J→ℂ)(ξ η:J→ℂ)(s:ι→ℂ)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (scale:∀ᶠt in F,(∀i,x t i=s t*X t i)∧∀j,y t j=s t*Z t j)
    (sn:∀ᶠt in F,s t≠0)(nz:∀ᶠt in F,(∀i,x t i≠0)∧∀j,y t j≠0)
    (radial:Tendsto s F (𝓝 0)∨Tendsto (fun t=>(s t)⁻¹) F (𝓝 0))
    (NX:∀i,Tendsto (fun t=>X t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>Z t j) F (𝓝 (η j))):
    NormalizedScaleData Y₀ τ k ξ η:=by
  let L:=activeLower ξ
  let U:=activeUpper η
  have nonX(i:J)(hi:i∈L):ξ i≠0:=(mem_filter.mp hi).2
  have nonZ(j:J)(hj:j∈U):η j≠0:=(mem_filter.mp hj).2
  have outX(i:J)(hi:i∈univ\L):ξ i=0:=by
    by_contra H;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,H⟩)
  have outZ(j:J)(hj:j∈univ\U):η j=0:=by
    by_contra H;exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,H⟩)
  have CB(c:Component Y₀ ξ η):
      (lowerComponent Y₀ ξ η c).card=(upperComponent Y₀ ξ η c).card:=
    (original_general_cluster_balance k hk nt ny Y HY x y X Z ξ η s _ _ S scale sn nz radial NX NZ
      (fun _=>lower_component_nonzero) (fun _=>upper_component_nonzero)
      (fun i hi j hj=>component_lower_exterior ny ξ η c hi hj)
      (fun j hj i hi=>component_upper_exterior ny ξ η c hj hi)).1
  obtain ⟨count,det⟩:=original_general_cluster_balance k hk nt ny Y HY x y X Z ξ η s L U S scale sn nz radial NX NZ nonX nonZ
    (fun i hi j hj=>one_side_zero_regular _ ny (Or.inl ⟨nonX i hi,outZ j hj⟩))
    (fun j hj i hi=>one_side_zero_regular _ ny (Or.inr ⟨outX i hi,nonZ j hj⟩))
  have low(i:J)(hi:i∈L)(j:J)(hj:j∈univ\U):homogeneousLink Y₀ (ξ i) (η j)=1:=by
    rw [outZ j hj];exact zero_upper_link _ ny (nonX i hi)
  have high(j:J)(hj:j∈U)(i:J)(hi:i∈univ\L):homogeneousLink Y₀ (ξ i) (η j)=1:=by
    rw [outX i hi];exact zero_lower_link _ ny BY (nonZ j hj)
  have LL:(∏i∈L,∏j∈univ\U,homogeneousLink Y₀ (ξ i) (η j))=1:=
    prod_eq_one (fun i hi=>prod_eq_one (fun j hj=>low i hi j hj))
  have UU:(∏j∈U,∏i∈univ\L,homogeneousLink Y₀ (ξ i) (η j))=1:=
    prod_eq_one (fun j hj=>prod_eq_one (fun i hi=>high j hj i hi))
  rw [LL,UU,mul_one,mul_one,prod_pow,prod_pow] at det
  exact ⟨CB,count,det⟩

theorem normalized_scale_data_forces_bounded_resonance {Y:Flavors}(ny:∀a,Y a≠0){τ:ℂ}{k:ℕ}
    (ξ η:J→ℂ)(H:NormalizedScaleData Y τ k ξ η)
    (nonzeroShape:(∃i,ξ i≠0)∨(∃j,η j≠0)):
    boundedDegreeResonance Y τ k (Fintype.card J):=by
  let L:=activeLower ξ
  let U:=activeUpper η
  obtain ⟨e,D,E,B⟩:=global_scale_monomial_bounded ny ξ η H.componentBalanced
  have det:=H.determinant
  change exponentDegree e=(U.card:ℤ) at D
  change (∏i∈L,ξ i)*exponentValue Y e=∏j∈U,η j at E
  rw [←E,mul_pow] at det
  have nonX(i:J)(hi:i∈L):ξ i≠0:=(mem_filter.mp hi).2
  have N:(∏i∈L,ξ i)^k≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr nonX)
  have R:τ^U.card*exponentValue Y e^k=1:=by
    apply mul_left_cancel₀ N
    calc
      _=τ^U.card*((∏i∈L,ξ i)^k*exponentValue Y e^k):=by ring
      _=(∏i∈L,ξ i)^k:=det.symm
      _=_:=by rw [mul_one]
  have pos:0<U.card:=by
    rcases nonzeroShape with ⟨i,G⟩|⟨j,G⟩
    · rw [←H.activeBalanced];exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,G⟩⟩
    · exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,G⟩⟩
  exact ⟨U.card,pos,card_le_univ _,e,D,B,R⟩

#print axioms normalized_scale_data_forces_bounded_resonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
