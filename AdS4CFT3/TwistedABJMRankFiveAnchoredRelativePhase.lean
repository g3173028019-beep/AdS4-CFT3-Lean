import AdS4CFT3.TwistedABJMTwoComponentRelativeAmplitude
import AdS4CFT3.TwistedABJMRankFiveAllActiveShape
import AdS4CFT3.TwistedABJMPrincipalFiniteComponentRadius
import AdS4CFT3.TwistedABJMUnitSquareReality
import AdS4CFT3.TwistedABJMGenericFiniteOrderNonresonance
/-! # Rank-five true opposite component phases

In the compulsory (3,2)+(2,3) shape, choose an actual lower
root z from the (3,2) component and an upper root w from the
(2,3) component. The path monomials move the determinant
ratio from the arbitrary quotient representatives to this
physical pair. Its exact k-th power is τ^5 times a chemical
divisor monomial to the k-th power, with integer degree four,
irrespective of the choice of anchor roots. Principal unit
chemistry and finite-order τ force a common radius. If the
actual repeated-root rows make z^k and τ w^k real, this ratio
forces a forbidden nonzero-degree chemical resonance. The
compulsory repeated-root phases are proved separately from
the true polynomial derivative. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

theorem rank_five_relative_anchored_power
    {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}
    (nx:∀i,ξ i≠0)(nz:∀i,η i≠0)
    {c d:Component Y ξ η}(ne:c≠d)(H:∀v:Component Y ξ η,v=c∨v=d)
    (Lc:(lowerComponent Y ξ η c).card=3)(Uc:(upperComponent Y ξ η c).card=2)
    (Ld:(lowerComponent Y ξ η d).card=2)(Ud:(upperComponent Y ξ η d).card=3)
    (N:Fintype.card J=5){i j:J}
    (hi:i∈lowerComponent Y ξ η c)(hj:j∈upperComponent Y ξ η d)
    {τ:ℂ}{k:ℕ}(det:(∏i:J,ξ i)^k=τ^(Fintype.card J)*(∏j:J,η j)^k):
    ∃e:Fin 4→ℤ,exponentDegree e=4∧(ξ i/η j)^k=τ^5*(exponentValue Y e)^k:=by
  let C:=actual_general_component_cartan_data ny ξ η c
  let D:=actual_general_component_cartan_data ny ξ η d
  have E:=actual_two_component_relative_amplitude_power ny nx nz ne H C D 1
    (by omega : (lowerComponent Y ξ η c).card=(upperComponent Y ξ η c).card+1)
    (by omega : (upperComponent Y ξ η d).card=(lowerComponent Y ξ η d).card+1) det
  rw [one_mul,N] at E
  obtain ⟨p,P,Pd⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hi).2)
  obtain ⟨q,Q,Qd⟩:=connected_exponent ny (chosen_component_relation (mem_filter.mp hj).2)
  let e:=C.upperExponent+D.upperExponent-(C.lowerExponent+D.lowerExponent)+(p-q)
  refine ⟨e,?_,?_⟩
  · have A:=C.lowerDegree
    have B:=C.upperDegree
    have M:=D.lowerDegree
    have K:=D.upperDegree
    rw [Lc] at A
    rw [Uc] at B
    rw [Ld] at M
    rw [Ud] at K
    simp only [Nat.cast_ofNat] at A B M K
    change exponentDegree p=0-nodeDegree c.out at Pd
    change exponentDegree q=1-nodeDegree d.out at Qd
    unfold e
    rw [exponentDegree_add,exponentDegree_sub,exponentDegree_add,exponentDegree_add,exponentDegree_sub,A,B,M,K,Pd,Qd]
    ring
  · change ξ i=vertexValue ξ η c.out*exponentValue Y p at P
    change η j=vertexValue ξ η d.out*exponentValue Y q at Q
    rw [P,Q,mul_div_mul_comm,mul_pow,E]
    unfold e
    rw [exponentValue_add ny,exponentValue_sub ny,exponentValue_add ny,exponentValue_add ny,
      exponentValue_sub ny,mul_pow]
    ring

theorem principal_exponent_value_norm_one (θ:Angles)(e:Fin 4→ℤ):
    ‖exponentValue (phaseFugacity θ) e‖=1:=by
  unfold exponentValue
  simp_rw [norm_prod,norm_zpow,principal_pole_factor_norm_one,one_zpow,prod_const_one]

theorem complex_positive_power_norm_one {a:ℂ}{k:ℕ}(hk:0<k)(H:‖a‖^k=1):‖a‖=1:=by
  rcases lt_trichotomy ‖a‖ 1 with L|L|L
  · have C:=pow_lt_pow_left₀ L (norm_nonneg a) hk.ne'
    rw [H,one_pow] at C;exact (lt_irrefl _ C).elim
  · exact L
  · have C:=pow_lt_pow_left₀ L zero_le_one hk.ne'
    rw [H,one_pow] at C;exact (lt_irrefl _ C).elim

theorem principal_rank_five_anchored_same_radius
    {θ:Angles}{z w τ:ℂ}{k:ℕ}(hk:0<k)(nw:w≠0)(ut:‖τ‖=1)
    {e:Fin 4→ℤ}(E:(z/w)^k=τ^5*(exponentValue (phaseFugacity θ) e)^k):
    ‖z‖=‖w‖:=by
  have H:=congrArg norm E
  simp only [norm_mul,norm_pow,ut,principal_exponent_value_norm_one,one_pow,one_mul] at H
  have T:=complex_positive_power_norm_one hk H
  rw [norm_div] at T
  exact (div_eq_iff (norm_ne_zero_iff.mpr nw)).mp T |>.trans (one_mul _)

theorem rank_five_anchored_real_phases_impossible
    {θ:Angles}(P:principalAngles θ)(A:integerIndependent θ)
    {z w τ:ℂ}(nw:w≠0){k r:ℕ}(hk:0<k)(hr:0<r)(T:τ^r=1)
    {e:Fin 4→ℤ}(D:exponentDegree e=4)
    (E:(z/w)^k=τ^5*(exponentValue (phaseFugacity θ) e)^k)
    (L:conj (z^k)=z^k)(U:conj (τ*w^k)=τ*w^k):False:=by
  have nt:τ≠0:=by intro N;rw [N,zero_pow hr.ne'] at T;exact zero_ne_one T
  have ut:‖τ‖=1:=complex_positive_power_norm_one hr (by simpa only [norm_pow,norm_one] using congrArg norm T)
  have F:(z^k)/(τ*w^k)=τ^4*(exponentValue (phaseFugacity θ) e)^k:=by
    rw [div_pow] at E
    have V: z^k=τ^5*(exponentValue (phaseFugacity θ) e)^k*w^k:=
      (div_eq_iff (pow_ne_zero _ nw)).mp E
    apply (div_eq_iff (mul_ne_zero nt (pow_ne_zero _ nw))).mpr
    rw [V]
    ring
  have R:conj (τ^4*(exponentValue (phaseFugacity θ) e)^k)=τ^4*(exponentValue (phaseFugacity θ) e)^k:=by
    rw [←F,map_div₀,L,U]
  have N:‖τ^4*(exponentValue (phaseFugacity θ) e)^k‖=1:=by
    simp [norm_mul,norm_pow,ut,principal_exponent_value_norm_one]
  have S:=unit_real_phase_square N R
  have H:=congrArg (fun a:ℂ=>a^r) S
  rw [one_pow,mul_pow,←pow_mul,←pow_mul,mul_pow,←pow_mul τ,Nat.mul_comm 8 r,pow_mul,T,one_pow,one_mul,←pow_mul] at H
  have G:=generic_resonant_degree_zero P A (Nat.mul_pos (Nat.mul_pos hk (show 0<2 by decide)) hr) H
  omega

#print axioms rank_five_relative_anchored_power
#print axioms principal_rank_five_anchored_same_radius
#print axioms rank_five_anchored_real_phases_impossible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
