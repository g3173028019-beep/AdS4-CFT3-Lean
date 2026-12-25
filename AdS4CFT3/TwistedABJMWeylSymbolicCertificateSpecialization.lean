import AdS4CFT3.TwistedABJMUniversalPhysicalQuotientPolynomials
/-! # Symbolic certificate specialization on the physical balanced torus

For any coefficient ring, a polynomial combination of
the universal saturated physical boundary equations
equal to a constant parameter factor h yields a true
complex exclusion certificate at every specialization
where h is nonzero. This is stronger and sounder than
inferring generic emptiness from a unit ideal at one
isolated parameter value.

For physical balanced ABJM fugacities use six variables:
three independent coordinates and their inverses. The
fourth matter fugacity is their inverse product as
required by the superpotential; its inverse is the
ordinary product. No balance or inverse relation is
lost under specialization. The fixed topological
fugacity remains an arbitrary complex coefficient. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {R:Type*}[CommRing R]

theorem symbolic_saturated_boundary_identity_specializes
    (φ:R→+*ℂ)(N k:ℕ)(τ:R)(Y Yi:Fin 4→R)(τ':ℂ)(Y':Flavors)
    (T:φ τ=τ')(F:φ∘Y=Y')(Inv:φ∘Yi=fun a=>(Y' a)⁻¹)(ny:∀a,Y' a≠0)
    (A:WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) R)(h:R)
    (H:∑i:WeylBoundaryEquation N,A i*nonzeroWeightWeylBoundaryEquationsR N k τ Y Yi i=MvPolynomial.C h)
    (nh:φ h≠0):
    pureWeylBoundaryExcludedAtRank N k τ' Y':=by
  have E:=congrArg (MvPolynomial.map φ) H
  simp only [map_sum,map_mul,nonzero_weight_weyl_equations_R_map,T,F,Inv,
    nonzero_weight_weyl_equations_R_complex,MvPolynomial.map_C] at E
  let B:WeylBoundaryEquation N→WeylBoundaryPolynomial N:=
    fun i=>MvPolynomial.C (φ h)⁻¹ * (MvPolynomial.map φ) (A i)
  apply pureWeyl_boundary_exclusion_from_exact_identity N k τ' Y' ny B
  calc
    (∑i:WeylBoundaryEquation N,B i*nonzeroWeightWeylBoundaryEquations N k τ' Y' i)=
      MvPolynomial.C (φ h)⁻¹*
        (∑i:WeylBoundaryEquation N,(MvPolynomial.map φ) (A i)*nonzeroWeightWeylBoundaryEquations N k τ' Y' i):=by
      unfold B
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _=1:=by rw [E,←map_mul,inv_mul_cancel₀ nh,map_one]

abbrev BalancedChemicalVariable:=Fin 3⊕Fin 3
abbrev BalancedChemicalRing:=MvPolynomial BalancedChemicalVariable ℂ

def symbolicBalancedFugacity:Fin 4→BalancedChemicalRing:=
  ![MvPolynomial.X (.inl 0),MvPolynomial.X (.inl 1),MvPolynomial.X (.inl 2),
    MvPolynomial.X (.inr 0)*MvPolynomial.X (.inr 1)*MvPolynomial.X (.inr 2)]

def symbolicBalancedInverse:Fin 4→BalancedChemicalRing:=
  ![MvPolynomial.X (.inr 0),MvPolynomial.X (.inr 1),MvPolynomial.X (.inr 2),
    MvPolynomial.X (.inl 0)*MvPolynomial.X (.inl 1)*MvPolynomial.X (.inl 2)]

def balancedChemicalVariableValues(Y:Flavors):BalancedChemicalVariable→ℂ:=
  Sum.elim (fun i=>Y i.castSucc) (fun i=>(Y i.castSucc)⁻¹)

def balancedChemicalSpecialization(Y:Flavors):BalancedChemicalRing→+*ℂ:=
  MvPolynomial.eval (balancedChemicalVariableValues Y)

theorem chemical_balance_last_factor {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Y 3=(Y 0*Y 1*Y 2)⁻¹∧(Y 3)⁻¹=Y 0*Y 1*Y 2:=by
  unfold balanced at B
  rw [Fin.prod_univ_four] at B
  have C:(Y 0*Y 1*Y 2)*Y 3=1:=by linear_combination B
  have E:Y 3=(Y 0*Y 1*Y 2)⁻¹:=by
    calc
      Y 3=(Y 0*Y 1*Y 2)⁻¹*((Y 0*Y 1*Y 2)*Y 3):=by
        rw [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (ny 0) (ny 1)) (ny 2)),one_mul]
      _=_:=by rw [C,mul_one]
  exact ⟨E,by rw [E,inv_inv]⟩

theorem symbolic_balanced_fugacity_specializes {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    balancedChemicalSpecialization Y∘symbolicBalancedFugacity=Y:=by
  funext a
  fin_cases a
  · simp [symbolicBalancedFugacity,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedFugacity,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedFugacity,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedFugacity,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
    rw [(chemical_balance_last_factor ny B).1,mul_inv_rev,mul_inv_rev]
    ring

theorem symbolic_balanced_inverse_specializes {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    balancedChemicalSpecialization Y∘symbolicBalancedInverse=fun a=>(Y a)⁻¹:=by
  funext a
  fin_cases a
  · simp [symbolicBalancedInverse,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedInverse,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedInverse,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
  · simp [symbolicBalancedInverse,balancedChemicalSpecialization,balancedChemicalVariableValues,Function.comp_apply]
    exact (chemical_balance_last_factor ny B).2.symm

def balancedSymbolicWeylBoundaryEquations(N k:ℕ)(τ:ℂ):
    WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) BalancedChemicalRing:=
  nonzeroWeightWeylBoundaryEquationsR N k (MvPolynomial.C τ) symbolicBalancedFugacity symbolicBalancedInverse

theorem balanced_symbolic_boundary_certificate_specializes(N k:ℕ)(τ:ℂ)
    (A:WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) BalancedChemicalRing)
    (h:BalancedChemicalRing)
    (C:∑i:WeylBoundaryEquation N,A i*balancedSymbolicWeylBoundaryEquations N k τ i=MvPolynomial.C h)
    (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y)(nz:balancedChemicalSpecialization Y h≠0):
    pureWeylBoundaryExcludedAtRank N k τ Y:=by
  exact symbolic_saturated_boundary_identity_specializes (balancedChemicalSpecialization Y) N k
    (MvPolynomial.C τ) symbolicBalancedFugacity symbolicBalancedInverse τ Y
    (by simp [balancedChemicalSpecialization]) (symbolic_balanced_fugacity_specializes ny B)
    (symbolic_balanced_inverse_specializes ny B) ny A h C nz

#print axioms symbolic_saturated_boundary_identity_specializes
#print axioms balanced_symbolic_boundary_certificate_specializes
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
