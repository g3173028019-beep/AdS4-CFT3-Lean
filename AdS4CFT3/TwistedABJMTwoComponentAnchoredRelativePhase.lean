import AdS4CFT3.TwistedABJMRankFiveAnchoredRelativePhase
/-! # General two-component relative-anchor phase obstruction

For two actual components with opposite positive imbalance δ,
the relative amplitude raised to δk is fixed by the global
Cartan determinant. Move the arbitrary representatives to
a lower anchor of the lower-heavy component and an upper
anchor of the upper-heavy component. The resulting chemical
divisor monomial has degree N−δ, independent of representative
nodes. At unit principal chemistry and finite-order τ the
anchors have equal radius. If the original repeated rows
force the two CS powers to be conjugation-real, the actual
Cartan monomial is a root of unity, contradicting generic
principal rigidity whenever N>δ. This is an exact two-component
constraint; the repeated-anchor phase hypotheses are verified
physically for components with one side of size two. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {J:Type*}[Fintype J][DecidableEq J]

theorem exponentValue_nsmul {Y:Flavors}(ny:∀a,Y a≠0)(n:ℕ)(e:Fin 4→ℤ):
    exponentValue Y (n•e)=(exponentValue Y e)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [succ_nsmul,exponentValue_add ny,ih,pow_succ]

theorem exponentDegree_nsmul (n:ℕ)(e:Fin 4→ℤ):exponentDegree (n•e)=(n:ℤ)*exponentDegree e:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [succ_nsmul,exponentDegree_add,ih];push_cast;ring

theorem true_two_component_anchored_relative_power
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}
    (nx:∀i,ξ i≠0)(nz:∀i,η i≠0)
    {c d:Component Y ξ η}(ne:c≠d)(All:∀v:Component Y ξ η,v=c∨v=d)
    {δ:ℕ}
    (Lc:(lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card+δ)
    (Ud:(upperComponent Y ξ η d).card=(lowerComponent Y ξ η d).card+δ)
    {i j:J}(hi:i∈lowerComponent Y ξ η c)(hj:j∈upperComponent Y ξ η d)
    {τ:ℂ}{k:ℕ}(det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    ∃e:Fin 4→ℤ,exponentDegree e=(Fintype.card J:ℤ)-(δ:ℤ)∧
      (ξ i/η j)^(δ*k)=τ^(Fintype.card J)*(exponentValue Y e)^k:=by
  let C:=actual_general_component_cartan_data ny ξ η c
  let D:=actual_general_component_cartan_data ny ξ η d
  have E:=actual_two_component_relative_amplitude_power ny nx nz ne All C D δ Lc Ud det
  obtain ⟨p,P,Pd⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hi).2)
  obtain ⟨q,Q,Qd⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hj).2)
  let e:=C.upperExponent+D.upperExponent-(C.lowerExponent+D.lowerExponent)+δ•(p-q)
  refine ⟨e,?_,?_⟩
  · have A:=C.lowerDegree
    have B:=C.upperDegree
    have M:=D.lowerDegree
    have K:=D.upperDegree
    change exponentDegree p=0-nodeDegree c.out at Pd
    change exponentDegree q=1-nodeDegree d.out at Qd
    have Z:activeUpper η=univ:=by ext i;simp [activeUpper,nz]
    have Tot:(∑v:Component Y ξ η,(upperComponent Y ξ η v).card)=Fintype.card J:=by
      rw [upper_component_card,Z,card_univ]
    have un:({c,d}:Finset (Component Y ξ η))=univ:=by
      apply eq_univ_of_forall
      intro v;simpa using All v
    rw [←un,sum_pair ne] at Tot
    have T:((upperComponent Y ξ η c).card:ℤ)+((upperComponent Y ξ η d).card:ℤ)=(Fintype.card J:ℤ):=by exact_mod_cast Tot
    unfold e
    rw [exponentDegree_add,exponentDegree_sub,exponentDegree_add,exponentDegree_add,exponentDegree_nsmul,
      exponentDegree_sub,A,B,M,K,Pd,Qd,Lc]
    have Ud':((upperComponent Y ξ η d).card:ℤ)=((lowerComponent Y ξ η d).card:ℤ)+(δ:ℤ):=by exact_mod_cast Ud
    push_cast
    rw [Ud'] at T ⊢
    rw [←T]
    ring
  · change ξ i=vertexValue ξ η c.out*exponentValue Y p at P
    change η j=vertexValue ξ η d.out*exponentValue Y q at Q
    rw [P,Q,mul_div_mul_comm,mul_pow,E]
    unfold e
    rw [exponentValue_add ny,exponentValue_sub ny,exponentValue_add ny,exponentValue_add ny,
      exponentValue_nsmul ny,exponentValue_sub ny,mul_pow,←pow_mul]
    ring

theorem principal_two_component_anchors_same_radius
    {θ:Angles}{z w τ:ℂ}{k δ N:ℕ}(hk:0<k)(hd:0<δ)(nw:w≠0)(ut:‖τ‖=1)
    {e:Fin 4→ℤ}(E:(z/w)^(δ*k)=τ^N*(exponentValue (phaseFugacity θ) e)^k):
    ‖z‖=‖w‖:=by
  have H:=congrArg norm E
  simp only [norm_mul,norm_pow,ut,principal_exponent_value_norm_one,one_pow,one_mul] at H
  have T:=complex_positive_power_norm_one (Nat.mul_pos hd hk) H
  rw [norm_div] at T
  exact (div_eq_iff (norm_ne_zero_iff.mpr nw)).mp T |>.trans (one_mul _)

theorem principal_two_component_anchor_real_phase_impossible
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {z w τ:ℂ}(nw:w≠0){k r δ N:ℕ}(hk:0<k)(hr:0<r)(hN:δ<N)(T:τ^r=1)
    {e:Fin 4→ℤ}(D:exponentDegree e=(N:ℤ)-(δ:ℤ))
    (E:(z/w)^(δ*k)=τ^N*(exponentValue (phaseFugacity θ) e)^k)
    (L:conj (z^k)=z^k)(U:conj (τ*w^k)=τ*w^k):False:=by
  have nt:τ≠0:=by intro Z;rw [Z,zero_pow hr.ne'] at T;exact zero_ne_one T
  have ut:‖τ‖=1:=complex_positive_power_norm_one hr (by simpa only [norm_pow,norm_one] using congrArg norm T)
  have F:((z^k)/(τ*w^k))^δ=τ^(N-δ)*(exponentValue (phaseFugacity θ) e)^k:=by
    rw [Nat.mul_comm δ k,pow_mul,div_pow,div_pow] at E
    have V:(z^k)^δ=τ^N*(exponentValue (phaseFugacity θ) e)^k*(w^k)^δ:=
      (div_eq_iff (pow_ne_zero _ (pow_ne_zero _ nw))).mp E
    rw [div_pow,mul_pow]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ (pow_ne_zero _ nw)))).mpr
    rw [V]
    rw [show τ^(N-δ)*(exponentValue (phaseFugacity θ) e)^k*(τ^δ*(w^k)^δ)=
      (τ^(N-δ)*τ^δ)*(exponentValue (phaseFugacity θ) e)^k*(w^k)^δ by ring,
      ←pow_add τ,Nat.sub_add_cancel hN.le]
  have R:conj (τ^(N-δ)*(exponentValue (phaseFugacity θ) e)^k)=τ^(N-δ)*(exponentValue (phaseFugacity θ) e)^k:=by
    rw [←F,map_pow,map_div₀,L,U]
  have N':‖τ^(N-δ)*(exponentValue (phaseFugacity θ) e)^k‖=1:=by
    simp [norm_mul,norm_pow,ut,principal_exponent_value_norm_one]
  have S:=unit_real_phase_square N' R
  have H:=congrArg (fun a:ℂ=>a^r) S
  rw [one_pow,mul_pow,←pow_mul,←pow_mul,mul_pow,←pow_mul τ,Nat.mul_comm ((N-δ)*2) r,pow_mul,T,one_pow,one_mul,←pow_mul] at H
  have G:=generic_resonant_degree_zero P A (Nat.mul_pos (Nat.mul_pos hk (show 0<2 by decide)) hr) H
  omega

#print axioms true_two_component_anchored_relative_power
#print axioms principal_two_component_anchor_real_phase_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
