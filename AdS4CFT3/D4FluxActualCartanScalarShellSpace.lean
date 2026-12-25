import AdS4CFT3.D4FluxActualCartanScalarShellCount

/-! # Actual Cartesian-null four-charge homogeneous scalar shell rank

A genuine homogeneous polynomial at four prescribed orbital
charges has coefficient support precisely in the finite
charged exponent shell. Conversely every monomial in that
shell realizes those conditions. The actual vector space is
thus the span of the original independent polynomial monomial
basis on these labels, with exact dimension just computed.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarShellSpace
open D4FluxActualNullScalarCartanProjection (orbitWeight ScalarWeightSupport)
open D4FluxActualCartanScalarShellCount (TorusLabel admissible true_orbital_shell_count)
open D4FluxActualCartanOrbitalOccupations (Ex absWeight)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def orbitalSpace (q:Fin 4→ℤ):Submodule ℂ P where
  carrier:={f|ScalarWeightSupport q f}
  zero_mem':=by intro e H;simp at H
  add_mem':=by
    intro u v U V e H
    rw [MvPolynomial.coeff_add] at H
    by_cases E:u.coeff e=0
    · rw [E,zero_add] at H;exact V e H
    · exact U e E
  smul_mem':=by
    intro a f H e E
    apply H e
    intro Z
    rw [MvPolynomial.coeff_smul,Z,smul_zero] at E
    exact E rfl
def shellSpace (n:ℕ) (q:Fin 4→ℤ):Submodule ℂ P:=
  homogeneousSubmodule Axis ℂ n⊓orbitalSpace q

def labelIndex (n:ℕ) (q:Fin 4→ℤ) (i:TorusLabel n q):Ex:=i.val.val
theorem labelIndex_inj (n:ℕ) (q:Fin 4→ℤ):Function.Injective (labelIndex n q):=
  fun a b E=>Subtype.ext (Subtype.ext E)

theorem true_shell_span (n:ℕ) (q:Fin 4→ℤ):
    shellSpace n q=Submodule.span ℂ (Set.range ((basisMonomials Axis ℂ) ∘ labelIndex n q)):=by
  apply le_antisymm
  · intro f H
    have A:f.IsHomogeneous n:=H.1
    have B:ScalarWeightSupport q f:=H.2
    have S:Set.range ((basisMonomials Axis ℂ) ∘ labelIndex n q)=
        (basisMonomials Axis ℂ) '' Set.range (labelIndex n q):=Set.range_comp _ _
    rw [S]
    apply (basisMonomials Axis ℂ).mem_span_image.mpr
    intro e he
    have N:f.coeff e≠0:=Finsupp.mem_support_iff.mp he
    have E:e.degree=n:=by
      rw [Finsupp.degree_eq_weight_one]
      exact A N
    exact ⟨⟨⟨e,E⟩,B e N⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change (monomial e.val.val 1:P)∈shellSpace n q
    refine ⟨?_,?_⟩
    · exact isHomogeneous_monomial 1 e.val.2
    · intro d H
      rw [coeff_monomial] at H
      by_cases E:e.val.val=d
      · subst d;exact e.2
      · simp [E,Ne.symm E] at H

instance shell_finite (n:ℕ) (q:Fin 4→ℤ):FiniteDimensional ℂ (shellSpace n q):=by
  rw [true_shell_span]
  exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span (Set.finite_range _))

theorem true_shell_rank_card (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (shellSpace n q)=Fintype.card (TorusLabel n q):=by
  rw [true_shell_span,finrank_span_eq_card ((basisMonomials Axis ℂ).linearIndependent.comp _ (labelIndex_inj n q))]

theorem exact_shell_rank (n:ℕ) (q:Fin 4→ℤ):
    Module.finrank ℂ (shellSpace n q)=if admissible n q then ((n-absWeight q)/2+3).choose 3 else 0:=by
  rw [true_shell_rank_card,true_orbital_shell_count]

end D4FluxActualCartanScalarShellSpace
#print axioms AdS4CFT3.D4FluxActualCartanScalarShellSpace.exact_shell_rank
