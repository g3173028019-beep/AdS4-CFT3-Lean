import AdS4CFT3.TwistedABJMRankThreeReducedNonzeroWeightIdealEquivalence
import AdS4CFT3.TwistedABJMRankThreeSymbolicGenericContinuity
/-! # Symbolic certificates in five variables, with exact torus specialization

The reduced N=3,k=τ=1 nonzero-weight pure-Weyl systems
are polynomial over the universal balanced chemical ring
with independent formal inverse variables. Their genuine
normalized coefficient substitution and formal quotient
Jacobian determinant commute with coefficient-ring maps.
A pair of symbolic identities modulo the three physical
inverse relations and with common coefficient factor h
thus yields the exact physical Weyl exclusion upon every
balanced nonzero specialization where h≠0. Together with
the already checked principal chiral-safe region this
would establish generic physical g≥2 signed continuity
from a concrete smaller symbolic certificate. Such a
certificate is not asserted to exist here. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {R S:Type*}[CommRing R][CommRing S]

def rankThreeReconstructedCoefficientsR(upper:Bool)(Y:Fin 4→R):CoeffIndex 3→MvPolynomial (Fin 5) R:=
  normalizedCertificateCoefficients upper (MvPolynomial.C∘Y)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

theorem rank_three_reconstructed_coefficients_R_map(φ:R→+*S)(upper:Bool)(Y:Fin 4→R)(i:CoeffIndex 3):
    MvPolynomial.map φ (rankThreeReconstructedCoefficientsR upper Y i)=
      rankThreeReconstructedCoefficientsR upper (φ∘Y) i:=by
  unfold rankThreeReconstructedCoefficientsR
  rw [normalized_certificate_coefficients_map]
  simp [Function.comp_def]

def rankThreeReconstructedQdetR(upper:Bool)(Y Yi:Fin 4→R):MvPolynomial (Fin 5) R:=
  MvPolynomial.eval₂ MvPolynomial.C (rankThreeReconstructedCoefficientsR upper Y)
    (quotientDeterminantPolynomialR 3 1 1 Y Yi)

theorem rank_three_reconstructed_Qdet_R_map(φ:R→+*S)(upper:Bool)(Y Yi:Fin 4→R):
    MvPolynomial.map φ (rankThreeReconstructedQdetR upper Y Yi)=
      rankThreeReconstructedQdetR upper (φ∘Y) (φ∘Yi):=by
  unfold rankThreeReconstructedQdetR
  rw [MvPolynomial.hom_eval₂]
  have Q:=quotient_determinant_polynomial_R_map φ 3 1 (1:R) Y Yi
  rw [map_one] at Q
  rw [←Q,MvPolynomial.eval₂_map]
  congr 2
  · apply RingHom.ext;intro a;simp
  · funext i; exact rank_three_reconstructed_coefficients_R_map φ upper Y i

def rankThreeReducedNonzeroWeightEquationsR(upper:Bool)(Y Yi:Fin 4→R):
    RankThreeNonzeroWeightReducedEquation→MvPolynomial (Fin 5) R
  | .inl i=>twoRemainderEquationValues upper (MvPolynomial.C∘Y)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) i
  | .inr _=>MvPolynomial.X 4*rankThreeReconstructedQdetR upper Y Yi-1

theorem rank_three_reduced_nonzero_weight_R_map [Nontrivial R](φ:R→+*S)(upper:Bool)(Y Yi:Fin 4→R)
    (i:RankThreeNonzeroWeightReducedEquation):
    MvPolynomial.map φ (rankThreeReducedNonzeroWeightEquationsR upper Y Yi i)=
      rankThreeReducedNonzeroWeightEquationsR upper (φ∘Y) (φ∘Yi) i:=by
  cases i with
  | inl i =>
    unfold rankThreeReducedNonzeroWeightEquationsR
    rw [two_remainder_equations_map]
    simp [Function.comp_def]
  | inr _ =>
    simp only [rankThreeReducedNonzeroWeightEquationsR,map_mul,map_sub,map_one,MvPolynomial.map_X,
      rank_three_reconstructed_Qdet_R_map]

theorem rank_three_reduced_nonzero_weight_R_complex(upper:Bool)(Y:Flavors)(i:RankThreeNonzeroWeightReducedEquation):
    rankThreeReducedNonzeroWeightEquationsR upper Y (fun a=> (Y a)⁻¹) i=
      rankThreeNonzeroWeightReducedEquations upper Y i:=by
  cases i <;>rfl

abbrev RankThreeReducedSymbolicPolynomial:=MvPolynomial (Fin 5) BalancedChemicalRing

def rankThreeReducedBalancedSymbolicEquations(upper:Bool):
    RankThreeNonzeroWeightReducedEquation→RankThreeReducedSymbolicPolynomial:=
  rankThreeReducedNonzeroWeightEquationsR upper symbolicBalancedFugacity symbolicBalancedInverse

theorem rank_three_reduced_symbolic_specializes(upper:Bool){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (i:RankThreeNonzeroWeightReducedEquation):
    MvPolynomial.map (balancedChemicalSpecialization Y) (rankThreeReducedBalancedSymbolicEquations upper i)=
      rankThreeNonzeroWeightReducedEquations upper Y i:=by
  unfold rankThreeReducedBalancedSymbolicEquations
  rw [rank_three_reduced_nonzero_weight_R_map,symbolic_balanced_fugacity_specializes ny B,
    symbolic_balanced_inverse_specializes ny B,rank_three_reduced_nonzero_weight_R_complex]

theorem rank_three_reduced_symbolic_certificate_mod_inverse_specializes
    (A:Bool→RankThreeNonzeroWeightReducedEquation→RankThreeReducedSymbolicPolynomial)
    (D:Bool→Fin 3→RankThreeReducedSymbolicPolynomial)(h:BalancedChemicalRing)
    (C:∀upper,(∑i:RankThreeNonzeroWeightReducedEquation,A upper i*rankThreeReducedBalancedSymbolicEquations upper i)+
      (∑a:Fin 3,D upper a*MvPolynomial.C (balancedChemicalInverseRelation a))=MvPolynomial.C h)
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(nz:balancedChemicalSpecialization Y h≠0):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y:=by
  let φ:=balancedChemicalSpecialization Y
  have D0:∀a:Fin 3,φ (balancedChemicalInverseRelation a)=0:=balanced_chemical_inverse_relation_vanishes Y ny
  let A':Bool→RankThreeNonzeroWeightReducedEquation→RankThreeNonzeroWeightReducedPolynomial:=
    fun upper i=>MvPolynomial.C (φ h)⁻¹*MvPolynomial.map φ (A upper i)
  apply rank_three_reduced_nonzero_weight_identity_excludes_pureWeyl ny B A'
  intro upper
  have E:=congrArg (MvPolynomial.map φ) (C upper)
  simp only [map_add,map_sum,map_mul,MvPolynomial.map_C,show ∀i, MvPolynomial.map φ
      (rankThreeReducedBalancedSymbolicEquations upper i)=rankThreeNonzeroWeightReducedEquations upper Y i from
      rank_three_reduced_symbolic_specializes upper ny B,
    D0,map_zero,mul_zero,sum_const_zero,add_zero] at E
  calc
    _=MvPolynomial.C (φ h)⁻¹*
      (∑i:RankThreeNonzeroWeightReducedEquation,MvPolynomial.map φ (A upper i)*rankThreeNonzeroWeightReducedEquations upper Y i):=by
      unfold A';rw [mul_sum]
      exact sum_congr rfl (fun _ _=>by ring)
    _=1:=by rw [E,←map_mul,inv_mul_cancel₀ nz,map_one]

theorem rank_three_smaller_symbolic_generic_signed_continuity
    (A:Bool→RankThreeNonzeroWeightReducedEquation→RankThreeReducedSymbolicPolynomial)
    (D:Bool→Fin 3→RankThreeReducedSymbolicPolynomial)(h:BalancedChemicalRing)
    (C:∀upper,(∑i:RankThreeNonzeroWeightReducedEquation,A upper i*rankThreeReducedBalancedSymbolicEquations upper i)+
      (∑a:Fin 3,D upper a*MvPolynomial.C (balancedChemicalInverseRelation a))=MvPolynomial.C h)
    (ψ:PrincipalAnglePoint)(R:ψ∈balancedCertificateSafePrincipal h):
    ∃V:Set PrincipalAnglePoint,IsOpen V∧Dense V∧
      ∀θ∈V,integerIndependent θ.val→
        ∀(g:ℕ),2≤g→∀(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))),
          ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
            (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=by
  let V:=balancedCertificateSafePrincipal h∩levelOneResultantSafePrincipal
  have Aopen:=balanced_certificate_safe_principal_open h
  have Adense:=balanced_certificate_safe_principal_dense h ψ R
  refine ⟨V,Aopen.inter level_one_resultant_safe_principal_open,
    Adense.inter_of_isOpen_left level_one_resultant_safe_principal_dense Aopen,?_⟩
  intro θ θV I g hg n Bn
  have W:=rank_three_reduced_symbolic_certificate_mod_inverse_specializes A D h C
    (phaseFugacity_nonzero θ.val) (phaseFugacity_balanced θ.property) θV.1
  exact level_one_resultant_safe_full_signed_index_continuous θ θV.2 I W g hg n Bn

#print axioms rank_three_reduced_symbolic_specializes
#print axioms rank_three_smaller_symbolic_generic_signed_continuity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
