import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Filtered lower singular values for finite Cartan Jacobians
A dimension-sensitive bound on a subspace controls the singular value of the
corresponding rank. This avoids losing the smallest angular clearance at every
row, as a uniform inverse norm estimate would.
-/
namespace AdS4CFT3.TwistedJacobianSingular
open Module LinearMap Finset InnerProductSpace Complex
open scoped ComplexConjugate
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem singular_lower (T : E →ₗ[ℂ] E) (k : ℕ) (hk : k < finrank ℂ E)
    (S : Submodule ℂ E) (hs : k < finrank ℂ S)
    (c : ℝ) (hc : 0 ≤ c) (coercive : ∀ v ∈ S, c * ‖v‖ ≤ ‖T v‖) :
    c ≤ T.singularValues k := by
  let n := finrank ℂ E
  let A := T.adjoint ∘ₗ T
  let sym := T.isSymmetric_adjoint_comp_self
  let en := sym.eigenvectorBasis (n := n) rfl
  let e : Fin (n-k) → Fin n := fun j => ⟨k+j, by have := j.isLt; omega⟩
  have he : Function.Injective e := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [e] at this; omega
  let basis := en ∘ e
  have ho : Orthonormal ℂ basis := en.orthonormal.comp e he
  let W := Submodule.span ℂ (Set.range basis)
  have hd : finrank ℂ W = n-k := by rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]
  have hdis : ¬ Disjoint S W := by
    intro h
    have := Submodule.finrank_add_finrank_le_of_disjoint h
    change finrank ℂ S + finrank ℂ W ≤ n at this
    omega
  have hne : S ⊓ W ≠ ⊥ := fun h => hdis (disjoint_iff.mpr h)
  obtain ⟨v, hv, hv0⟩ : ∃ v : E, v ∈ S ⊓ W ∧ v ≠ 0 := by
    by_contra! h
    apply hne
    apply le_antisymm _ bot_le
    intro x hx
    simpa using h x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv.2
  have hAv : A v = ∑ j, ((↑(sym.eigenvalues (n := n) rfl (e j)) : ℂ)*a j) • basis j := by
    rw [← ha, map_sum]
    apply sum_congr rfl
    intro j _
    simp only [map_smul, basis, Function.comp_apply, A, en, sym.apply_eigenvectorBasis]
    rw [smul_smul, mul_comm]
    rfl
  have hn : ‖v‖^2 = ∑ j, ‖a j‖^2 := by
    rw [← ha, @norm_sq_eq_re_inner ℂ, ho.inner_sum]
    change Complex.re (∑ j, conj (a j) * a j) = _
    simp only [Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have ht : ‖T v‖^2 = ∑ j, sym.eigenvalues (n := n) rfl (e j) * ‖a j‖^2 := by
    rw [@norm_sq_eq_re_inner ℂ, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply]
    change (⟪v, A v⟫_ℂ).re = _
    rw [hAv, ← ha, ho.inner_sum, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [show conj (a j) * ((↑(sym.eigenvalues (n := n) rfl (e j)) : ℂ) * a j) =
      (↑(sym.eigenvalues (n := n) rfl (e j)) : ℂ) * (conj (a j) * a j) by ring,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hbound : ‖T v‖^2 ≤ T.singularValues k ^ 2 * ‖v‖^2 := by
    rw [ht, hn, mul_sum, T.sq_singularValues_of_lt rfl hk]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply sym.eigenvalues_antitone rfl
    change k ≤ k+j
    omega
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : c*‖v‖ ≤ ‖T v‖ := coercive v hv.1
  have h2 : ‖T v‖ ≤ T.singularValues k * ‖v‖ := by
    apply le_of_sq_le_sq
    · nlinarith only [hbound]
    · exact mul_nonneg (T.singularValues_nonneg _) hvpos.le
  exact le_of_mul_le_mul_right (h1.trans h2) hvpos

/-- Product of individual rank-sensitive coercivity estimates. -/
theorem determinant_lower (T : E →ₗ[ℂ] E) (c : ℕ → ℝ)
    (hc : ∀ k < finrank ℂ E, 0 ≤ c k)
    (hS : ∀ k < finrank ℂ E, ∃ S : Submodule ℂ E,
      k < finrank ℂ S ∧ ∀ v ∈ S, c k * ‖v‖ ≤ ‖T v‖) :
    (∏ k ∈ range (finrank ℂ E), c k) ≤ ‖T.det‖ := by
  rw [← T.normDet_eq_norm_det, T.normDet_eq_prod_singularValues]
  apply prod_le_prod₀
  · intro k hk; exact hc k (mem_range.mp hk)
  · intro k hk
    obtain ⟨S, hs, h⟩ := hS k (mem_range.mp hk)
    exact singular_lower T k (mem_range.mp hk) S hs (c k) (hc k (mem_range.mp hk)) h


theorem inverse_multiplier {a M B : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (h : M^2 ≤ 2*B^2 + a*M*B) : M ≤ (2+a)*B := by
  by_cases hmb : M ≤ B
  · nlinarith [mul_nonneg ha hB]
  · have hp : 0 < M := hB.trans_lt (lt_of_not_ge hmb)
    apply le_of_mul_le_mul_right _ hp
    have hx : B*(2*B) ≤ M*(2*B) := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hmb)) (by positivity)
    nlinarith only [h,hx]

/-- Order coordinates from best to worst clearance; a bound on vectors
supported on the first k+1 coordinates controls the k-th descending singular value. -/
theorem ordered_row_filter (T : E →ₗ[ℂ] E)
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) (A : ℕ → ℝ)
    (hA : ∀ k < finrank ℂ E, 0 ≤ A k)
    (hrow : ∀ k < finrank ℂ E, ∀ v : E,
      (∀ i : Fin (finrank ℂ E), k < i.val → b.repr v i = 0) →
      ‖v‖^2 ≤ 2*‖T v‖^2 + A k*‖v‖*‖T v‖) :
    (∏ k ∈ range (finrank ℂ E), 1/(2+A k)) ≤ ‖T.det‖ := by
  apply determinant_lower T _ (fun k hk => by have := hA k hk; positivity)
  intro k hk
  let e : Fin (k+1) → Fin (finrank ℂ E) := fun j => ⟨j, by have := j.isLt; omega⟩
  have he : Function.Injective e := by intro i j h; apply Fin.ext; have hh := congrArg (fun x : Fin (finrank ℂ E) => x.val) h; exact hh
  let basis := b ∘ e
  have ho := b.orthonormal.comp e he
  let S := Submodule.span ℂ (Set.range basis)
  refine ⟨S, ?_, ?_⟩
  · rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin]; omega
  · intro v hv
    have hz : ∀ i : Fin (finrank ℂ E), k < i.val → b.repr v i = 0 := by
      intro i hi
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
      rw [b.repr_apply_apply, ← ha, inner_sum]
      apply sum_eq_zero
      intro j _
      have hj : e j ≠ i := by
        intro h
        have h' := congrArg Fin.val h
        have hj' := j.isLt
        dsimp [e] at h'
        omega
      simp [basis, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i (e j), Ne.symm hj]
    have h := inverse_multiplier (hA k hk) (norm_nonneg v) (norm_nonneg (T v))
      (hrow k hk v hz)
    have hp : 0 < 2+A k := by linarith [hA k hk]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hp]
    exact h.trans_eq (mul_comm _ _)

#print axioms singular_lower
#print axioms determinant_lower
#print axioms ordered_row_filter
end
end AdS4CFT3.TwistedJacobianSingular
