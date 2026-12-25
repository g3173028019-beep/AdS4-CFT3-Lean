import AdS4CFT3.TwistedABJMRankThreePhysicalNormalizedAnchorCoefficients
import AdS4CFT3.TwistedABJMRankThreeLevelOneDenseGenericRegion
/-! # Smaller rank-three actual nonzero-Qdet Weyl boundary certificate

At N=3,k=τ=1 every true matter-regular Weyl-degenerate
quotient zero gives one of the two symmetric four-variable
seven-equation systems. Its six original monic coefficients
are precisely the polynomial reconstruction from those
variables. Evaluating the genuine formal quotient
determinant on the reconstructed coefficient vector and
introducing only its reciprocal w gives eight polynomial
equations in five variables.

A genuine nonzero-Qdet Weyl boundary yields a common zero
of one of these smaller saturated systems. Thus a pair of
explicit polynomial unit identities is sufficient for the
actual necessary nonzero-weight boundary exclusion, without
requiring disappearance of all zero-weight Weyl roots.
The converse for this reduced NONZERO-Qdet system is not
asserted here; the arbitrary-rank original-coordinate
saturation already has a checked exact converse. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

abbrev RankThreeNonzeroWeightReducedPolynomial:=MvPolynomial (Fin 5) ℂ
abbrev RankThreeNonzeroWeightReducedEquation:=Fin 7⊕Unit

def rankThreeReconstructedCoefficientPolynomials(upper:Bool)(Y:Flavors):
    CoeffIndex 3→RankThreeNonzeroWeightReducedPolynomial:=
  normalizedCertificateCoefficients upper (MvPolynomial.C∘Y)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

theorem rank_three_reconstructed_coefficient_eval(upper:Bool)(Y:Flavors)(v:Fin 5→ℂ)(i:CoeffIndex 3):
    MvPolynomial.eval v (rankThreeReconstructedCoefficientPolynomials upper Y i)=
      normalizedCertificateCoefficients upper Y (v 0) (v 1) (v 2) (v 3) i:=by
  unfold rankThreeReconstructedCoefficientPolynomials
  rw [normalized_certificate_coefficients_map]
  simp [Function.comp_def]

def rankThreeReconstructedQdetPolynomial(upper:Bool)(Y:Flavors):RankThreeNonzeroWeightReducedPolynomial:=
  MvPolynomial.eval₂ MvPolynomial.C (rankThreeReconstructedCoefficientPolynomials upper Y)
    (quotientDeterminantPolynomial 3 1 1 Y)

theorem rank_three_reconstructed_Qdet_eval(upper:Bool)(Y:Flavors)(v:Fin 5→ℂ):
    MvPolynomial.eval v (rankThreeReconstructedQdetPolynomial upper Y)=
      (quotientJacobian 1 1 Y (normalizedCertificateCoefficients upper Y (v 0) (v 1) (v 2) (v 3))).det:=by
  unfold rankThreeReconstructedQdetPolynomial
  rw [MvPolynomial.eval_eval₂]
  have E:(MvPolynomial.eval v).comp (MvPolynomial.C:ℂ→+*RankThreeNonzeroWeightReducedPolynomial)=RingHom.id ℂ:=by
    apply RingHom.ext
    intro a
    simp
  simp only [E,rank_three_reconstructed_coefficient_eval,MvPolynomial.eval₂_id]
  rw [quotient_determinant_polynomial_eval]

def rankThreeNonzeroWeightReducedEquations(upper:Bool)(Y:Flavors):
    RankThreeNonzeroWeightReducedEquation→RankThreeNonzeroWeightReducedPolynomial
  | .inl i=>twoRemainderEquationValues upper (MvPolynomial.C∘Y)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) i
  | .inr _=>MvPolynomial.X 4*rankThreeReconstructedQdetPolynomial upper Y-1

theorem rank_three_nonzero_weight_reduced_first_seven_eval(upper:Bool)(Y:Flavors)(v:Fin 5→ℂ)(i:Fin 7):
    MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper Y (.inl i))=
      twoRemainderEquationValues upper Y (v 0) (v 1) (v 2) (v 3) i:=by
  unfold rankThreeNonzeroWeightReducedEquations
  rw [two_remainder_equations_map]
  simp [Function.comp_def]

theorem rank_three_nonzero_weight_reduced_det_equation_eval(upper:Bool)(Y:Flavors)(v:Fin 5→ℂ):
    MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper Y (.inr ()))=
      v 4*(quotientJacobian 1 1 Y (normalizedCertificateCoefficients upper Y (v 0) (v 1) (v 2) (v 3))).det-1:=by
  simp only [rankThreeNonzeroWeightReducedEquations,map_sub,map_mul,MvPolynomial.eval_X,
    rank_three_reconstructed_Qdet_eval,map_one]

theorem actual_rank_three_nonzero_weight_pureWeyl_reduced_zero
    {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint 3)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows 1 1 Y (coefficientMap z)=0)
    (D:(quotientJacobian 1 1 Y (coefficientMap z)).det≠0)
    (W:¬(Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z))):
    ∃upper:Bool,∃v:Fin 5→ℂ,∀j:RankThreeNonzeroWeightReducedEquation,
      MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper Y j)=0:=by
  have C:∃upper:Bool,∃s1 s2 s3 u:ℂ,(∀i:Fin 7,twoRemainderEquationValues upper Y s1 s2 s3 u i=0)∧
      normalizedCertificateCoefficients upper Y s1 s2 s3 u=coefficientMap z:=by
    by_cases E:Function.Injective (lowerTuple z)
    · have N:¬Function.Injective (upperTuple z):=fun I=>W ⟨E,I⟩
      obtain ⟨s1,s2,s3,u,V,A⟩:=actual_rank_three_upper_normalized_coefficients ny B z R Q N
      exact ⟨true,s1,s2,s3,u,V,A⟩
    · obtain ⟨s1,s2,s3,u,V,A⟩:=actual_rank_three_lower_normalized_coefficients ny B z R Q E
      exact ⟨false,s1,s2,s3,u,V,A⟩
  obtain ⟨upper,s1,s2,s3,u,V,A⟩:=C
  let d:=(quotientJacobian 1 1 Y (coefficientMap z)).det
  let v:Fin 5→ℂ:=![s1,s2,s3,u,d⁻¹]
  refine ⟨upper,v,?_⟩
  intro j
  cases j with
  | inl i =>
    rw [rank_three_nonzero_weight_reduced_first_seven_eval]
    exact V i
  | inr _ =>
    rw [rank_three_nonzero_weight_reduced_det_equation_eval]
    change d⁻¹*(quotientJacobian 1 1 Y (normalizedCertificateCoefficients upper Y s1 s2 s3 u)).det-1=0
    rw [A,inv_mul_cancel₀ D,sub_self]

theorem rank_three_reduced_nonzero_weight_identity_excludes_pureWeyl {Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (A:Bool→RankThreeNonzeroWeightReducedEquation→RankThreeNonzeroWeightReducedPolynomial)
    (C:∀upper,∑i:RankThreeNonzeroWeightReducedEquation,A upper i*rankThreeNonzeroWeightReducedEquations upper Y i=1):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y:=by
  intro z R Q D
  by_contra W
  obtain ⟨upper,v,V⟩:=actual_rank_three_nonzero_weight_pureWeyl_reduced_zero ny B z R Q D W
  have E:=congrArg (MvPolynomial.eval v) (C upper)
  simp only [map_sum,map_mul,V,mul_zero,sum_const_zero,map_one] at E
  exact zero_ne_one E

theorem rank_three_full_original_index_from_reduced_nonzero_weight_identity
    (θ:PrincipalAnglePoint)(mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val)
    (A:Bool→RankThreeNonzeroWeightReducedEquation→RankThreeNonzeroWeightReducedPolynomial)
    (C:∀upper,∑i:RankThreeNonzeroWeightReducedEquation,A upper i*
      rankThreeNonzeroWeightReducedEquations upper (phaseFugacity θ.val) i=1)
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property) (principalHalfFugacity p.val)) θ:=
  level_one_resultant_safe_full_signed_index_continuous θ mem I
    (rank_three_reduced_nonzero_weight_identity_excludes_pureWeyl (phaseFugacity_nonzero θ.val)
      (phaseFugacity_balanced θ.property) A C) g hg n Bn

#print axioms rank_three_reconstructed_Qdet_eval
#print axioms actual_rank_three_nonzero_weight_pureWeyl_reduced_zero
#print axioms rank_three_full_original_index_from_reduced_nonzero_weight_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
