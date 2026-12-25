import AdS4CFT3.TwistedABJMActualFlavorReflectionFullIndex
import AdS4CFT3.TwistedABJMHalfTurnPrincipalFlavorParity
/-! # Physical principal chamber and generic flavor reflection

On the central region 0<θ_a<1/2 with total θ=1, reflection
θ'_a=1/2−θ_{a+2 mod 4} stays in the same physical positive
principal chamber and realizes the true half-lift exactly.
Generic integer independence is preserved: an integral
relation at θ' gives one at θ upon multiplying by two and
using θ₃=1−θ₀−θ₁−θ₂. Thus the functional covariance
relates genuinely generic physical points, unlike the
restricted fixed locus with θ₀+θ₂=θ₁+θ₃=1/2, which is
explicitly resonant. Odd-level holonomy additionally changes
sign. No same-point zero is inferred in the generic chamber. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def principalHalfTurnReflection(θ:Angles):Angles:=![1/2-θ 2,1/2-θ 3,1/2-θ 0,1/2-θ 1]

theorem principal_half_turn_reflection_twice(θ:Angles):principalHalfTurnReflection (principalHalfTurnReflection θ)=θ:=by
  funext a
  fin_cases a <;>simp [principalHalfTurnReflection]

theorem principal_half_turn_reflection_angles {θ:Angles}(P:principalAngles θ)(A:∀a,θ a<1/2):
    principalAngles (principalHalfTurnReflection θ)∧∀a,principalHalfTurnReflection θ a<1/2:=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a
    fin_cases a <;>simp [principalHalfTurnReflection] <;>linarith [A 0,A 1,A 2,A 3]
  · have E:=P.2
    rw [Fin.sum_univ_four] at E ⊢
    simp [principalHalfTurnReflection]
    linarith
  · intro a
    fin_cases a <;>simp [principalHalfTurnReflection] <;>linarith [P.1 0,P.1 1,P.1 2,P.1 3]

theorem principal_half_turn_reflection_phase(θ:Angles):
    phaseFugacity (principalHalfTurnReflection θ)=halfTurnFlavorReflection (phaseFugacity θ):=by
  have HH:rankOneRelativeAngle (2⁻¹:ℝ)= -1:=by simpa [one_div] using rank_one_relative_angle_half
  funext a
  simp_rw [phase_fugacity_eq_relative_angle]
  fin_cases a <;>simp [principalHalfTurnReflection,halfTurnFlavorReflection] <;>
    rw [sub_eq_add_neg,rank_one_relative_angle_add,rank_one_relative_angle_neg,HH,neg_one_mul,phase_fugacity_eq_relative_angle]

theorem principal_half_turn_reflection_half_lift(θ:Angles):
    principalHalfFugacity (principalHalfTurnReflection θ)=halfTurnHalfLiftReflection (principalHalfFugacity θ):=by
  funext a
  fin_cases a
  · change pairedPrincipalSquareRoot (1/2-θ 2)=I/pairedPrincipalSquareRoot (θ 2)
    exact paired_principal_half_angle_exchange (θ 2)
  · change pairedPrincipalSquareRoot (1/2-θ 3)=I/pairedPrincipalSquareRoot (θ 3)
    exact paired_principal_half_angle_exchange (θ 3)
  · change pairedPrincipalSquareRoot (1/2-θ 0)=I/pairedPrincipalSquareRoot (θ 0)
    exact paired_principal_half_angle_exchange (θ 0)
  · change pairedPrincipalSquareRoot (1/2-θ 1)=I/pairedPrincipalSquareRoot (θ 1)
    exact paired_principal_half_angle_exchange (θ 1)

theorem principal_half_turn_reflection_integer_independent {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ):
    integerIndependent (principalHalfTurnReflection θ):=by
  intro a b c d E
  have S:=P.2
  rw [Fin.sum_univ_four] at S
  have E':(a:ℝ)*(1/2-θ 2)+(b:ℝ)*(1/2-θ 3)+(c:ℝ)*(1/2-θ 0)=(d:ℝ):=E
  have L:((2*(b-c):ℤ):ℝ)*θ 0+((2*b:ℤ):ℝ)*θ 1+((2*(b-a):ℤ):ℝ)*θ 2=
    ((2*d-a+b-c:ℤ):ℝ):=by
    push_cast
    linear_combination 2*E'+2*(b:ℝ)*S
  obtain ⟨A,B,C,D⟩:=I (2*(b-c)) (2*b) (2*(b-a)) (2*d-a+b-c) L
  omega

theorem principal_reflection_general_full_index {θ:Angles}(P:principalAngles θ)(A:∀a,θ a<1/2)
    {N k:ℕ}{τ:ℂ}(nt:τ≠0)(hk:0<k)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let θ':=principalHalfTurnReflection θ
    let P':=(principal_half_turn_reflection_angles P A).1
    originalActiveAllGenusIndex g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
      N k (halfTurnHolonomy k τ) (phaseFugacity_nonzero θ') (phaseFugacity_balanced P')
      (principalHalfFugacity θ')=
      halfTurnGeneralFluxPhase N n*originalActiveAllGenusIndex g n Bn N k τ
        (phaseFugacity_nonzero θ) (phaseFugacity_balanced P) (principalHalfFugacity θ):=by
  dsimp only
  let θ':=principalHalfTurnReflection θ
  let P':=(principal_half_turn_reflection_angles P A).1
  let Y:=phaseFugacity θ
  let ny:=phaseFugacity_nonzero θ
  let Bal:=phaseFugacity_balanced P
  let H:=principalHalfFugacity θ
  let F : {Y:Flavors // (∀a,Y a≠0)∧balanced Y}→ℂ :=
    fun s=>originalActiveAllGenusIndex g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
      N k (halfTurnHolonomy k τ) s.property.1 s.property.2 (principalHalfFugacity θ')
  have C:=joint_half_turn_full_index_covariance (N:=N) ny Bal (principal_half_fugacity_valid P) nt hk g n Bn
  rw [←principal_half_turn_reflection_half_lift θ] at C
  have D : (⟨phaseFugacity θ',⟨phaseFugacity_nonzero θ',phaseFugacity_balanced P'⟩⟩ : {Y:Flavors // (∀a,Y a≠0)∧balanced Y})=
      ⟨halfTurnFlavorReflection Y,⟨half_turn_flavor_reflection_nonzero ny,half_turn_flavor_reflection_balanced Bal⟩⟩:=
    Subtype.ext (principal_half_turn_reflection_phase θ)
  exact (congrArg F D).trans C

#print axioms principal_half_turn_reflection_integer_independent
#print axioms principal_reflection_general_full_index
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
