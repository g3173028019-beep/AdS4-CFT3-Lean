import AdS4CFT3.TwistedABJMNonzeroWeightWeylBoundaryExactIdeal
import Mathlib.RingTheory.Nullstellensatz
/-! # Necessary and sufficient finite algebraic certificate at every rank

The exact nonzero-Qdet pure-Weyl boundary system is a unit
ideal if and only if the physical exclusion proposition
holds. Hilbert's Nullstellensatz over the algebraically
closed complex field gives the converse, not only
sufficiency of a supplied certificate. Finite ideal
generation then provides the existence of the explicit
polynomial identity sum A_i F_i = 1 precisely when
the physical boundary is absent.

This is a criterion, not an unconditional index
continuity theorem or an assertion that the unit ideal
condition holds at generic principal couplings. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Polynomial

theorem finite_complex_polynomial_system_no_zero_iff_unit_ideal
    {σ J:Type*}[Finite σ](F:J→MvPolynomial σ ℂ):
    (¬∃v:σ→ℂ,∀i:J,MvPolynomial.eval v (F i)=0)↔
      Ideal.span (Set.range F)=⊤:=by
  constructor
  · intro H
    by_contra ne
    obtain ⟨M,mM,mI⟩:=Ideal.exists_le_maximal (Ideal.span (Set.range F)) ne
    obtain ⟨v,E⟩:=MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ mM
    apply H
    refine ⟨v,fun i=>?_⟩
    have Mv:F i∈M:=mI (Ideal.subset_span ⟨i,rfl⟩)
    rw [E,MvPolynomial.mem_vanishingIdeal_singleton_iff] at Mv
    simpa only [MvPolynomial.aeval_eq_eval] using Mv
  · intro H
    rintro ⟨v,V⟩
    have A:v∈MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range F)):=by
      rw [MvPolynomial.zeroLocus_span]
      rintro p ⟨i,rfl⟩
      simpa only [MvPolynomial.aeval_eq_eval] using V i
    rw [H,MvPolynomial.zeroLocus_top] at A
    exact A

theorem finite_complex_polynomial_no_zero_iff_identity
    {σ J:Type*}[Finite σ][Fintype J](F:J→MvPolynomial σ ℂ):
    (¬∃v:σ→ℂ,∀i:J,MvPolynomial.eval v (F i)=0)↔
    (∃A:J→MvPolynomial σ ℂ,∑i:J,A i*F i=1):=by
  rw [finite_complex_polynomial_system_no_zero_iff_unit_ideal]
  constructor
  · intro H
    have M:(1:MvPolynomial σ ℂ)∈Ideal.span (Set.range F):=by rw [H];exact Submodule.mem_top
    exact Ideal.mem_span_range_iff_exists_fun.mp M
  · rintro ⟨A,E⟩
    apply Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨A,E⟩

theorem pureWeyl_boundary_exclusion_iff_unit_ideal(N k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    pureWeylBoundaryExcludedAtRank N k τ Y↔
      Ideal.span (Set.range (nonzeroWeightWeylBoundaryEquations N k τ Y))=⊤:=by
  rw [pureWeyl_boundary_exclusion_iff_no_polynomial_common_zero N k τ Y ny,
    finite_complex_polynomial_system_no_zero_iff_unit_ideal]

theorem pureWeyl_boundary_exclusion_iff_finite_identity(N k:ℕ)(τ:ℂ)(Y:Flavors)(ny:∀a,Y a≠0):
    pureWeylBoundaryExcludedAtRank N k τ Y↔
    ∃A:WeylBoundaryEquation N→WeylBoundaryPolynomial N,
      ∑i:WeylBoundaryEquation N,A i*nonzeroWeightWeylBoundaryEquations N k τ Y i=1:=by
  rw [pureWeyl_boundary_exclusion_iff_no_polynomial_common_zero N k τ Y ny,
    finite_complex_polynomial_no_zero_iff_identity]

#print axioms pureWeyl_boundary_exclusion_iff_unit_ideal
#print axioms pureWeyl_boundary_exclusion_iff_finite_identity
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
