import AdS4CFT3.RadialHamiltonian
import AdS4CFT3.HilbertResolvent

/-! The radial Jacobi realization has no further finite real spectral
parameters and every regular real shift has a compact bounded inverse.
This follows on the physical radial weighted L² space, not merely on a
sequence space. -/
noncomputable section
namespace AdS4CFT3.RadialResolvent
open RadialOrthogonality RadialCompleteness RadialHamiltonian HilbertResolvent
open scoped LinearPMap

theorem escapes (Δ : ℝ) (l : ℕ) (hΔ : 1/2 < Δ) :
    Escapes (eigen Δ l) := by
  intro a
  obtain ⟨N,hN⟩ := exists_nat_gt (max a 1)
  have ha : a < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hOne : (1:ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨Finset.range N,?_⟩
  intro n hn
  have hn' : N ≤ n := le_of_not_gt (mt Finset.mem_range.mpr hn)
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn'
  have hp : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  change a ≤ (n:ℝ)*(n+l+Δ)
  have hpos : (1:ℝ) ≤ n := by linarith
  nlinarith [mul_nonneg hp (show 0 ≤ (n:ℝ)+l+Δ-1 by linarith)]

theorem regular_iff (Δ : ℝ) (l : ℕ) (hΔ : 1/2 < Δ) (z : ℝ) :
    Regular (op Δ l hΔ) z ↔ ∀ n, eigen Δ l n ≠ z :=
  HilbertResolvent.regular_iff _ _ _ (escapes Δ l hΔ)

theorem compact_inverse (Δ : ℝ) (l : ℕ) (hΔ : 1/2 < Δ) (z : ℝ)
    (hz : ∀ n, eigen Δ l n ≠ z) :
    ∃ R : H Δ l →L[ℝ] H Δ l, Resolves (op Δ l hΔ) z R ∧ IsCompactOperator R :=
  HilbertResolvent.compact_resolvent _ _ _ (escapes Δ l hΔ) hz

theorem compact_at_neg_one (Δ : ℝ) (l : ℕ) (hΔ : 1/2 < Δ) :
    ∃ R : H Δ l →L[ℝ] H Δ l, Resolves (op Δ l hΔ) (-1) R ∧ IsCompactOperator R := by
  apply compact_inverse
  intro n hn
  have hp : 0 ≤ eigen Δ l n := by unfold eigen; positivity
  linarith

end AdS4CFT3.RadialResolvent
#print axioms AdS4CFT3.RadialResolvent.compact_inverse
