import AdS4CFT3.TwistedABJMFullAllGenusUnitTauReality
import AdS4CFT3.TwistedABJMFluxLatticeGenusFactorization
/-! # Genuine positive antiunitarily fixed-sector weights at even exponents

For an actual active Weyl orbit fixed by the compensated
antiunitary exchange, the reference handle K and each
primitive magnetic character χ_a are individually real
and nonzero, because they are genuine balanced physical
weights. Whenever g−1 and the three independent flux
components n_a are even integers, every such fixed orbit
therefore has strictly positive real weight.

This applies to arbitrary rank and unit τ, without
requiring a particular cyclic cover. It provides a
positive subensemble, not positivity of the complete
signed sum: nonfixed conjugate-paired orbits can still
cancel that contribution. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

theorem real_nonzero_even_zpow_positive {z:ℂ}(C:conj z=z)(nz:z≠0)(m:ℤ):
    ∃r:ℝ,0<r∧z^(2*m)=(r:ℂ):=by
  have E:=congrArg Complex.im C
  simp only [Complex.conj_im] at E
  have zi:z.im=0:=by linarith
  have R:z=(z.re:ℂ):=by apply Complex.ext <;>simp [zi]
  have nr:z.re≠0:=by intro D;apply nz;rw [R,D,Complex.ofReal_zero]
  refine ⟨(z.re^m)^2,sq_pos_of_ne_zero (zpow_ne_zero _ nr),?_⟩
  rw [mul_comm (2:ℤ) m,zpow_mul,R]
  simp [zpow_two]

theorem compensated_anti_fixed_reference_and_magnetic_real
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:compensatedAntiOrbit T nell L U B o=o):
    let c:=actualActiveWeylQuotientEquiv (unit_chemical_ne_zero U) B o
    conj (quotientReferenceHandle (unit_chemical_ne_zero U) B H c)=quotientReferenceHandle (unit_chemical_ne_zero U) B H c∧
      ∀i:Fin 3,conj (quotientMagneticCharacter (unit_chemical_ne_zero U) B H i c)=
        quotientMagneticCharacter (unit_chemical_ne_zero U) B H i c:=by
  dsimp only
  have Eq(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
      conj (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o)=
        physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o:=by
    have E:=compensated_anti_orbital_weight T nell L U B HL g n Bn o
    rw [F] at E
    exact E.symm
  constructor
  · unfold quotientReferenceHandle
    rw [←physicalWeylOrbitalWeight_eq_quotient 2 referenceGenusTwoTwist reference_genus_two_twist_balanced]
    exact Eq _ _ reference_genus_two_twist_balanced
  · intro i
    unfold quotientMagneticCharacter
    rw [←physicalWeylOrbitalWeight_eq_quotient 1 (primitiveMagneticTwist i) (primitive_magnetic_twist_balanced i)]
    exact Eq _ _ (primitive_magnetic_twist_balanced i)

theorem compensated_anti_fixed_even_exponents_positive
    (T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)(U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:compensatedAntiOrbit T nell L U B o=o):
    ∃r:ℝ,0<r∧physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o=(r:ℂ):=by
  let ny:=unit_chemical_ne_zero U
  let c:=actualActiveWeylQuotientEquiv ny B o
  obtain ⟨K,V⟩:=compensated_anti_fixed_reference_and_magnetic_real T nell L U B HL o F
  obtain ⟨a,pa,A⟩:=real_nonzero_even_zpow_positive K (quotient_reference_handle_nonzero ny B HL c) t
  obtain ⟨b,pb,B1⟩:=real_nonzero_even_zpow_positive (V 0) (quotient_magnetic_character_nonzero ny B HL 0 c) m1
  obtain ⟨d,pd,D⟩:=real_nonzero_even_zpow_positive (V 1) (quotient_magnetic_character_nonzero ny B HL 1 c) m2
  obtain ⟨e,pe,E⟩:=real_nonzero_even_zpow_positive (V 2) (quotient_magnetic_character_nonzero ny B HL 2 c) m3
  refine ⟨a*b*d*e,mul_pos (mul_pos (mul_pos pa pb) pd) pe,?_⟩
  rw [physicalWeylOrbitalWeight_eq_quotient g n Bn ny B H o,
    actual_quotient_flux_genus_factorization ny B HL g n Bn,G,E1,E2,E3]
  change (quotientReferenceHandle ny B H c)^(2*t)*(quotientMagneticCharacter ny B H 0 c)^(2*m1)*
    (quotientMagneticCharacter ny B H 1 c)^(2*m2)*(quotientMagneticCharacter ny B H 2 c)^(2*m3)=_
  rw [A,B1,D,E]
  push_cast
  rfl

#print axioms compensated_anti_fixed_reference_and_magnetic_real
#print axioms compensated_anti_fixed_even_exponents_positive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
