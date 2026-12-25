import AdS4CFT3.M2CherednikLabeledPrincipalRow
/-! # Faithful finite-N polynomial normal ordering

At the largest momentum degree of an alleged vanishing relation, an
actual polynomial test recovers a prescribed Weyl channel. Varying the
regular basepoint and its invariant first jet recovers every polynomial
coefficient. No restriction on the complex Cherednik parameter c is
needed; in particular no genericity assumption on the FI deformation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
variable {N:ℕ}

theorem normal_kernel_zero (c:ℂ)(A:Coefficients N)(zero:normalAction N c A=0):A=0:=by
  by_contra ne
  have nonempty:A.support.Nonempty:=Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨⟨g,b⟩,inside,upper⟩:=Finset.exists_max_image A.support (fun u:Label N=>height u.2) nonempty
  have van:A (g,b)=0:=by
    apply regular_points_determine
    intro x regular
    have empty:principalSlice A g (height b) x=0:=by
      apply MvPolynomial.funext
      intro y
      obtain ⟨F,row⟩:=isolate_principal_row c A (height b) upper g x y regular
      rw [zero,LinearMap.zero_apply,map_zero] at row
      rw [map_zero]
      exact (mul_eq_zero.mp row.symm).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)
    have eq:=read_principal_coefficient A g b x inside
    rw [empty] at eq
    simpa using eq.symm
  exact Finsupp.mem_support_iff.mp inside van

/-- Independence in the genuine endomorphism algebra of the polynomial representation. -/
theorem faithful_normal_order (c:ℂ):Function.Injective (normalAction N c):=by
  intro A B eq
  apply sub_eq_zero.mp
  apply normal_kernel_zero c
  rw [map_sub,eq,sub_self]

theorem normal_equality_iff (c:ℂ)(A B:Coefficients N):
    normalAction N c A=normalAction N c B ↔ ∀u,A u=B u:=by
  constructor
  · intro eq;rw [faithful_normal_order c eq];simp
  · intro eq;rw [Finsupp.ext eq]

/-- An experiment (a polynomial input and evaluation point) separates any two
distinct ordered operators. The input need not be a symmetric state. -/
theorem separating_polynomial_test (c:ℂ)(A B:Coefficients N)(different:A≠B):
    ∃F:State N,∃x:Position N,
      MvPolynomial.eval x (normalAction N c A F)≠MvPolynomial.eval x (normalAction N c B F):=by
  by_contra h
  push_neg at h
  apply different;apply faithful_normal_order c
  apply LinearMap.ext;intro F;apply MvPolynomial.funext;exact h F

#print axioms normal_kernel_zero
#print axioms faithful_normal_order
end AdS4CFT3.M2CherednikPBW
