import AdS4CFT3.TwistedABJMRankThreeReducedNonzeroWeightExactRealization
import AdS4CFT3.TwistedABJMNonzeroWeightWeylNullstellensatzEquivalence
/-! # Exact smaller rank-three nonzero-weight ideal criterion

For rank three at k=τ=1, the five-variable, eight-equation
systems retain all matter-regular repeated-root loci with
nonzero actual quotient determinant. The determinant-preserving
realization has proved the converse as well as necessity.
Nullstellensatz now establishes that the exact physical
nonzero-weight Weyl boundary exclusion is equivalent to
a pair of finite unit identities in those FIVE variables.
No stronger exclusion of all zero-determinant repeated roots
is required. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial
variable {Y:Flavors}

theorem rank_three_pureWeyl_exclusion_iff_reduced_no_zero(ny:∀a,Y a≠0)(B:balanced Y):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y↔
      ∀upper:Bool,¬∃v:Fin 5→ℂ,∀j:RankThreeNonzeroWeightReducedEquation,
        MvPolynomial.eval v (rankThreeNonzeroWeightReducedEquations upper Y j)=0:=by
  have E:=actual_rank_three_nonzero_weight_reduced_zero_iff ny B
  constructor
  · intro W upper V
    obtain ⟨z,R,Q,D,J⟩:=E.mpr ⟨upper,V⟩
    exact J (W z R Q D)
  · intro H z R Q D
    by_contra W
    obtain ⟨upper,v,V⟩:=E.mp ⟨z,R,Q,D,W⟩
    exact H upper ⟨v,V⟩

theorem rank_three_pureWeyl_exclusion_iff_reduced_unit_ideals(ny:∀a,Y a≠0)(B:balanced Y):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y↔∀upper:Bool,
      Ideal.span (Set.range (rankThreeNonzeroWeightReducedEquations upper Y))=⊤:=by
  rw [rank_three_pureWeyl_exclusion_iff_reduced_no_zero ny B]
  constructor
  · intro H upper
    exact (finite_complex_polynomial_system_no_zero_iff_unit_ideal _).mp (H upper)
  · intro H upper
    exact (finite_complex_polynomial_system_no_zero_iff_unit_ideal _).mpr (H upper)

theorem rank_three_pureWeyl_exclusion_iff_reduced_finite_identities(ny:∀a,Y a≠0)(B:balanced Y):
    pureWeylBoundaryExcludedAtRank 3 1 1 Y↔
      ∃A:Bool→RankThreeNonzeroWeightReducedEquation→RankThreeNonzeroWeightReducedPolynomial,
        ∀upper,∑j:RankThreeNonzeroWeightReducedEquation,A upper j*rankThreeNonzeroWeightReducedEquations upper Y j=1:=by
  rw [rank_three_pureWeyl_exclusion_iff_reduced_no_zero ny B]
  constructor
  · intro H
    have V(upper:Bool):= (finite_complex_polynomial_no_zero_iff_identity
      (rankThreeNonzeroWeightReducedEquations upper Y)).mp (H upper)
    exact ⟨fun upper=>(V upper).choose,fun upper=>(V upper).choose_spec⟩
  · rintro ⟨A,H⟩ upper
    exact (finite_complex_polynomial_no_zero_iff_identity _).mpr ⟨A upper,H upper⟩

#print axioms rank_three_pureWeyl_exclusion_iff_reduced_finite_identities
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
