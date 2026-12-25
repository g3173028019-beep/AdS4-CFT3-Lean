import AdS4CFT3.TwistedABJMBalancedSymbolicCertificatePrincipalDensity
import AdS4CFT3.TwistedABJMPhysicalTorusIdealCertificate
/-! # Exact generic-continuity reduction for rank three level one

The independently checked principal finite-chiral resultant
region is relatively open dense. If the actual nonzero-Qdet
pure-Weyl boundary ideal admits a symbolic coefficient
identity modulo the physical torus inverse relations,
with a coefficient factor h nonvanishing at one principal
point, its own nonzero region is relatively open dense.
Intersecting those two regions yields complete original
signed active-index continuity at every integer-independent
point, for all g≥2 and balanced integral twists.

Both the genuine symbolic identity and the reference
nonzero factor are essential premises; neither follows
from the previously verified isolated chiral sample or
from a single specialized unit-ideal witness. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Set

theorem rank_three_level_one_symbolic_generic_continuity
    (A:WeylBoundaryEquation 3→MvPolynomial (WeylBoundaryVariable 3) BalancedChemicalRing)
    (D:Fin 3→MvPolynomial (WeylBoundaryVariable 3) BalancedChemicalRing)
    (h:BalancedChemicalRing)
    (C:(∑i:WeylBoundaryEquation 3,A i*balancedSymbolicWeylBoundaryEquations 3 1 1 i)+
        (∑a:Fin 3,D a*MvPolynomial.C (balancedChemicalInverseRelation a))=MvPolynomial.C h)
    (ψ:PrincipalAnglePoint)(R:ψ∈balancedCertificateSafePrincipal h):
    ∃V:Set PrincipalAnglePoint,IsOpen V∧Dense V∧
      ∀θ∈V,integerIndependent θ.val→
        ∀(g:ℕ),2≤g→∀(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))),
          ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
            (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=by
  let V:=balancedCertificateSafePrincipal h∩levelOneResultantSafePrincipal
  have Aopen:=balanced_certificate_safe_principal_open h
  have Adense:=balanced_certificate_safe_principal_dense h ψ R
  have Dopen:=level_one_resultant_safe_principal_open
  have Ddense:=level_one_resultant_safe_principal_dense
  refine ⟨V,Aopen.inter Dopen,Adense.inter_of_isOpen_left Ddense Aopen,?_⟩
  intro θ θV I g hg n Bn
  have W:=balanced_symbolic_certificate_mod_inverse_relations_specializes 3 1 1 A D h C
    (phaseFugacity θ.val) (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) θV.1
  exact level_one_resultant_safe_full_signed_index_continuous θ θV.2 I W g hg n Bn

#print axioms rank_three_level_one_symbolic_generic_continuity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
