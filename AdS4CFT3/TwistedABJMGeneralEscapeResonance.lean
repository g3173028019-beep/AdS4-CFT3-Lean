import AdS4CFT3.TwistedABJMGeneralComponentDegree
/-! # Discrete necessary resonance for any escaping four-flavor Bethe shape
At either divergent or collapsing radial scale, every active
collision component has equal node counts even when its exterior
links have nontrivial limits. The full active scale has exterior
ratio zero or infinity, and therefore exact normalized determinant
conservation without matter factors. Combining *all* components
gives τ^m times a degree-m divisor monomial raised to k equal to 1.
No assumptions of reciprocal masses, Weyl-distinct limiting roots,
single connected component, or dominance are used. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

def degreeResonance (Y:Flavors)(τ:ℂ)(k N:ℕ):Prop:=
  ∃m:ℕ,0<m∧m≤N∧∃e:Fin 4→ℤ,exponentDegree e=(m:ℤ)∧τ^m*(exponentValue Y e)^k=1

theorem normalized_general_escape_forces_resonance(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)(Y:ι→Flavors)(HY:Tendsto Y F (𝓝 Y₀))
    (x y X Z:ι→J→ℂ)(ξ η:J→ℂ)(s:ι→ℂ)
    (S:∀ᶠt in F,solutions k τ (Y t) (x t) (y t))
    (scale:∀ᶠt in F,(∀i,x t i=s t*X t i)∧∀j,y t j=s t*Z t j)
    (sn:∀ᶠt in F,s t≠0)(nz:∀ᶠt in F,(∀i,x t i≠0)∧∀j,y t j≠0)
    (radial:Tendsto s F (𝓝 0)∨Tendsto (fun t=>(s t)⁻¹) F (𝓝 0))
    (NX:∀i,Tendsto (fun t=>X t i) F (𝓝 (ξ i)))
    (NZ:∀j,Tendsto (fun t=>Z t j) F (𝓝 (η j)))
    (nonzeroShape:(∃i,ξ i≠0)∨(∃j,η j≠0)):
    degreeResonance Y₀ τ k (Fintype.card J):=by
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
  obtain ⟨e,D,E⟩:=global_scale_monomial ny ξ η CB
  change exponentDegree e=(U.card:ℤ) at D
  change (∏i∈L,ξ i)*exponentValue Y₀ e=∏j∈U,η j at E
  rw [←E,mul_pow] at det
  have N:(∏i∈L,ξ i)^k≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr nonX)
  have R:τ^U.card*exponentValue Y₀ e^k=1:=by
    apply mul_left_cancel₀ N
    calc
      _=τ^U.card*((∏i∈L,ξ i)^k*exponentValue Y₀ e^k):=by ring
      _=(∏i∈L,ξ i)^k:=det.symm
      _=_:=by rw [mul_one]
  have pos:0<U.card:=by
    rcases nonzeroShape with ⟨i,H⟩|⟨j,H⟩
    · rw [←count];exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,H⟩⟩
    · exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,H⟩⟩
  exact ⟨U.card,pos,card_le_univ _,e,D,R⟩

#print axioms normalized_general_escape_forces_resonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
