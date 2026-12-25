import AdS4CFT3.M2HiggsRankTwoConeRelation
import Mathlib.RingTheory.Ideal.Quotient.Operations
/-! # The exact A₁ presentation of the physical N=2 relative Higgs ring
The map is the substitution of genuine trace-free brane coordinates.
The image equality uses finite-rank trace exclusion; the kernel uses
independent parity tests and monic polynomial division. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwo
open AdS4CFT3.M2HiggsMixedTrace

theorem pure_value (P:Cover):coneValue (Polynomial.C P)=pullback (MvPolynomial.expand 2 P):=by
  change pullback (coverValue (Polynomial.C P))=_;rw [test_C]

theorem mixed_value:coneValue Polynomial.X=B:=by
  change pullback (coverValue Polynomial.X)=B
  rw [test_X,mid,map_mul];simp [pullback,B]

theorem generators_evaluate:
    coneValue (Polynomial.C (MvPolynomial.X false))=A ∧
    coneValue Polynomial.X=B ∧ coneValue (Polynomial.C (MvPolynomial.X true))=D:=by
  refine ⟨?_,mixed_value,?_⟩ <;>rw [pure_value,MvPolynomial.expand_X,map_pow] <;>simp [pullback,A,D]

theorem pure_value_in_quadrics (P:Cover):pullback (MvPolynomial.expand 2 P)∈quadrics:=by
  have gen (s:Bool):pullback (MvPolynomial.expand 2 (MvPolynomial.X s))∈quadrics:=by
    cases s
    · rw [←pure_value,generators_evaluate.1];exact Algebra.subset_adjoin (by simp)
    · rw [←pure_value,generators_evaluate.2.2];exact Algebra.subset_adjoin (by simp)
  induction P using MvPolynomial.induction_on with
  | C c=>rw [MvPolynomial.expand_C,show pullback (MvPolynomial.C c)=MvPolynomial.C c from pullback.commutes c]
         exact quadrics.algebraMap_mem c
  | add P Q p q=>rw [map_add,map_add];exact quadrics.add_mem p q
  | mul_X P s p=>rw [map_mul,map_mul];exact quadrics.mul_mem p (gen s)

theorem cone_range:coneValue.range=quadrics:=by
  apply le_antisymm
  · rintro F ⟨P,rfl⟩
    induction P using Polynomial.induction_on' with
    | add P Q p q=>rw [map_add];exact quadrics.add_mem p q
    | monomial n a=>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      change coneValue (Polynomial.C a)*(coneValue Polynomial.X)^n∈quadrics
      rw [mixed_value,pure_value]
      have b:B∈quadrics:=Algebra.subset_adjoin (by simp)
      exact quadrics.mul_mem (pure_value_in_quadrics a) (quadrics.pow_mem b _)
  · apply Algebra.adjoin_le;intro F mem
    rcases mem with rfl|rfl|h
    · exact ⟨_,generators_evaluate.1⟩
    · exact ⟨_,mixed_value⟩
    · rw [Set.mem_singleton_iff] at h;subst F;exact ⟨_,generators_evaluate.2.2⟩

/-- ℂ[A,D][B]/(B²−AD) ≃ ℂ[Sym²(ℂ²)]_relative in the original
normalized brane variables, including the apex. -/
def physical_A1_presentation:
    (Source ⧸ Ideal.span ({equation}:Set Source))≃ₐ[ℂ]relativeRing 2:=
  (Ideal.quotientEquivAlgOfEq ℂ physical_relation_ideal.symm).trans
    ((Ideal.quotientKerEquivRange coneValue).trans
      (Subalgebra.equivOfEq _ _ (cone_range.trans entire_two_brane_cone)))

#print axioms cone_range
#print axioms physical_A1_presentation
end AdS4CFT3.M2HiggsRankTwo

