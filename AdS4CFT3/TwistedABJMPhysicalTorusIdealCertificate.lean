import AdS4CFT3.TwistedABJMWeylSymbolicCertificateSpecialization
/-! # Symbolic certificates modulo the true torus inverse relations

The six polynomial chemical coordinates are an
unrestricted affine cover until imposing u_a v_a=1.
A genuine symbolic certificate may require these
relations: it need not be an identity before assuming
the formal inverse variables are actually inverses.
Allow extra ideal generators C(u_a v_a−1) and show
their exact vanishing after every physical balanced
specialization. The resulting nonzero parameter
factor yields the true physical Weyl exclusion.

This is the precise polynomial-ring substitute for a
Laurent coefficient ring; no artificial off-torus
nonzero condition is demanded of the certificate. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

def balancedChemicalInverseRelation(i:Fin 3):BalancedChemicalRing:=
  MvPolynomial.X (.inl i)*MvPolynomial.X (.inr i)-1

theorem balanced_chemical_inverse_relation_vanishes(Y:Flavors)(ny:∀a,Y a≠0)(i:Fin 3):
    balancedChemicalSpecialization Y (balancedChemicalInverseRelation i)=0:=by
  simp only [balancedChemicalSpecialization,balancedChemicalInverseRelation,map_sub,map_mul,MvPolynomial.eval_X,
    balancedChemicalVariableValues,Sum.elim_inl,Sum.elim_inr,map_one]
  rw [mul_inv_cancel₀ (ny i.castSucc),sub_self]

theorem balanced_symbolic_certificate_mod_inverse_relations_specializes(N k:ℕ)(τ:ℂ)
    (A:WeylBoundaryEquation N→MvPolynomial (WeylBoundaryVariable N) BalancedChemicalRing)
    (D:Fin 3→MvPolynomial (WeylBoundaryVariable N) BalancedChemicalRing)
    (h:BalancedChemicalRing)
    (C:(∑i:WeylBoundaryEquation N,A i*balancedSymbolicWeylBoundaryEquations N k τ i)+
        (∑a:Fin 3,D a*MvPolynomial.C (balancedChemicalInverseRelation a))=MvPolynomial.C h)
    (Y:Flavors)(ny:∀a,Y a≠0)(B:balanced Y)(nz:balancedChemicalSpecialization Y h≠0):
    pureWeylBoundaryExcludedAtRank N k τ Y:=by
  let φ:=balancedChemicalSpecialization Y
  have t:φ (MvPolynomial.C τ)=τ:=by simp [φ,balancedChemicalSpecialization]
  have F:φ∘symbolicBalancedFugacity=Y:=symbolic_balanced_fugacity_specializes ny B
  have I:φ∘symbolicBalancedInverse=fun a=>(Y a)⁻¹:=symbolic_balanced_inverse_specializes ny B
  have E:=congrArg (MvPolynomial.map φ) C
  simp only [map_add,map_sum,map_mul,balancedSymbolicWeylBoundaryEquations,
    nonzero_weight_weyl_equations_R_map,t,F,I,nonzero_weight_weyl_equations_R_complex,MvPolynomial.map_C] at E
  have D0:∀a:Fin 3,φ (balancedChemicalInverseRelation a)=0:=balanced_chemical_inverse_relation_vanishes Y ny
  simp only [D0,map_zero,mul_zero,sum_const_zero,add_zero] at E
  let A':WeylBoundaryEquation N→WeylBoundaryPolynomial N:=fun i=>MvPolynomial.C (φ h)⁻¹*MvPolynomial.map φ (A i)
  apply pureWeyl_boundary_exclusion_from_exact_identity N k τ Y ny A'
  calc
    (∑i:WeylBoundaryEquation N,A' i*nonzeroWeightWeylBoundaryEquations N k τ Y i)=
      MvPolynomial.C (φ h)⁻¹*
      (∑i:WeylBoundaryEquation N,MvPolynomial.map φ (A i)*nonzeroWeightWeylBoundaryEquations N k τ Y i):=by
      unfold A'
      rw [mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    _=1:=by rw [E,←map_mul,inv_mul_cancel₀ nz,map_one]

#print axioms balanced_symbolic_certificate_mod_inverse_relations_specializes
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
