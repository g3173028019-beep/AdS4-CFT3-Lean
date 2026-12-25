import AdS4CFT3.TwistedABJMRankThreeLevelOneResultantAnalyticDensity
import AdS4CFT3.TwistedABJMRankThreeFullBoundaryNoReducedRoots
import AdS4CFT3.TwistedABJMGenericPrincipalDensity
/-! # A dense open level-one resultant-safe principal region
The two inequivalent actual isolated-square resultants are
nonzero on a relatively open dense set of the positive principal
simplex, by their chemical polynomial representation,
nonzero exact rational reference, and holomorphic line
perturbations. At every integer-independent point in this
actual open dense set, k=τ=1 finite nonzero physical chiral
limits are completely excluded (including mixed Weyl/matter).
This is not an unconditional pure-Weyl theorem or a result
about all higher levels. Under the separate nonzero-det
pure-Weyl exclusion the full regular active complex index is
continuous at g≥2. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Set

theorem chemical_poly_evaluation_continuous(p:MvPolynomial (Fin 4) ℂ):
    Continuous (fun Y:Flavors=>MvPolynomial.eval Y p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const (y:=a))
  | add p q hp hq =>
    have E:(fun Y:Flavors=>MvPolynomial.eval Y (p+q))=(fun Y:Flavors=>MvPolynomial.eval Y p)+(fun Y:Flavors=>MvPolynomial.eval Y q):=by
      funext Y;simp only [map_add,Pi.add_apply]
    rw [E];exact hp.add hq
  | mul_X p i hp =>
    have E:(fun Y:Flavors=>MvPolynomial.eval Y (p*MvPolynomial.X i))=(fun Y:Flavors=>MvPolynomial.eval Y p)*(fun Y:Flavors=>Y i):=by
      funext Y;simp only [map_mul,MvPolynomial.eval_X,Pi.mul_apply]
    rw [E];exact hp.mul (continuous_apply i)

def levelOneResultantSafePrincipal:Set PrincipalAnglePoint:=
  {θ | levelOneSquareResultant (phaseFugacity θ.val)≠0∧
    levelOneSquareResultant (orientDoublets (phaseFugacity θ.val) true false)≠0}

theorem level_one_resultant_safe_principal_open:IsOpen levelOneResultantSafePrincipal:=by
  let f:PrincipalAnglePoint→ℂ:=fun θ=>MvPolynomial.eval (phaseFugacity θ.val) levelOneChemicalResultant
  let g:PrincipalAnglePoint→ℂ:=fun θ=>MvPolynomial.eval
    (orientDoublets (phaseFugacity θ.val) true false) levelOneChemicalResultant
  have F:Continuous f:=(chemical_poly_evaluation_continuous _).comp
    (phase_fugacity_continuous.comp continuous_subtype_val)
  have G:Continuous g:=(chemical_poly_evaluation_continuous _).comp
    ((orientDoublets_continuous true false).comp (phase_fugacity_continuous.comp continuous_subtype_val))
  have E:levelOneResultantSafePrincipal={θ|f θ≠0}∩{θ|g θ≠0}:=by
    ext θ
    simp only [levelOneResultantSafePrincipal,mem_setOf_eq,mem_inter_iff,f,g,
      level_one_chemical_resultant_eval (phaseFugacity_balanced θ.property),
      level_one_chemical_resultant_eval (orientDoublets_balanced (phaseFugacity_balanced θ.property) true false)]
  rw [E]
  exact ((isOpen_ne: IsOpen {z:ℂ|z≠0}).preimage F).inter
    ((isOpen_ne: IsOpen {z:ℂ|z≠0}).preimage G)

theorem level_one_resultant_safe_principal_dense:Dense levelOneResultantSafePrincipal:=by
  apply Metric.dense_iff.mpr
  intro θ ε ep
  obtain ⟨ψ,P,H,A,B⟩:=principal_level_one_nearby_two_nonzero_resultants θ.property ep
  let ψ':PrincipalAnglePoint:=⟨ψ,P⟩
  refine ⟨ψ',?_,A,B⟩
  rw [Metric.mem_ball]
  change dist ψ θ.val<ε
  rw [dist_eq_norm]
  exact H

theorem level_one_resultant_safe_no_reduced_roots (θ:PrincipalAnglePoint)
    (mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val):
    ∀l u:Bool,¬SquareReducedRoot 1 1 (orientDoublets (phaseFugacity θ.val) l u):=by
  let Y:=phaseFugacity θ.val
  have ny:=phaseFugacity_nonzero θ.val
  have B:=phaseFugacity_balanced θ.property
  have D:Y 0≠Y 1:=(generic_principal_doublets_distinct θ.property I).1
  have L:levelOneQuarticLeading Y≠0:=principal_level_one_leading_nonzero θ.property
  have L':levelOneQuarticLeading (orientDoublets Y true false)≠0:=by
    unfold levelOneQuarticLeading
    change (Y 1)^2*Y 2*(1-Y 1*Y 0)≠0
    rw [mul_comm (Y 1) (Y 0)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ny 1)) (ny 2))
      (sub_ne_zero.mpr (Ne.symm (phase_pair_not_inverse θ.property (a:=0) (b:=1) (by decide))))
  have H₀:¬SquareReducedRoot 1 1 Y:=level_one_joint_certificate_no_reduced_root ny B D
    (fun z P Q=>level_one_resultant_nonzero_excludes_common_root B L mem.1 P Q)
  have H₁:¬SquareReducedRoot 1 1 (orientDoublets Y true false):=
    level_one_joint_certificate_no_reduced_root (orientDoublets_nonzero ny true false)
      (orientDoublets_balanced B true false) D.symm
      (fun z P Q=>level_one_resultant_nonzero_excludes_common_root
        (orientDoublets_balanced B true false) L' mem.2 P Q)
  exact square_no_root_all_orientations one_ne_zero ny B H₀ H₁

theorem level_one_resultant_safe_finite_chiral_excluded (θ:PrincipalAnglePoint)
    (mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val):
    PrincipalFiniteChiralExcluded 3 1 1 θ.val:=
  rank_three_principal_finite_chiral_excluded_of_no_reduced_roots θ.property I
    (k:=1) (r:=1) (τ:=1) (by decide) (by decide) (by simp)
    (level_one_resultant_safe_no_reduced_roots θ mem I)

theorem level_one_resultant_safe_full_signed_index_continuous
    (θ:PrincipalAnglePoint)(mem:θ∈levelOneResultantSafePrincipal)(I:integerIndependent θ.val)
    (W:pureWeylBoundaryExcludedAtRank 3 1 1 (phaseFugacity θ.val))
    (g:ℕ)(hg:2≤g)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ContinuousAt (fun p:PrincipalAnglePoint=>originalActiveAllGenusIndex g n Bn 3 1 1
      (phaseFugacity_nonzero p.val) (phaseFugacity_balanced p.property)
      (principalHalfFugacity p.val)) θ:=
  rank_three_principal_full_signed_active_continuous_of_no_reduced_roots g hg n Bn θ I
    (k:=1) (r:=1) (τ:=1) (by decide) (by decide) (by simp)
    (level_one_resultant_safe_no_reduced_roots θ mem I) W

#print axioms level_one_resultant_safe_principal_open
#print axioms level_one_resultant_safe_principal_dense
#print axioms level_one_resultant_safe_full_signed_index_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
