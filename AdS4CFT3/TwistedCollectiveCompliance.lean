import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
/-!
# Dual stiffness of the collective radial mode

The Bethe radial Schur block has the form L + B A⁻¹ Bᵀ.  Translation kills L
but is not a free zero mode: Bᵀ 1 = k 1.  The remaining stiffness is a
compliance of the *angular* problem.  We first give the variational formula
and its two rank-independent comparison principles.  The formulas use a
real positive definite stiffness A, not an elementwise inverse.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CollectiveCompliance
open Matrix Finset
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compliance (A : Matrix ι ι ℝ) (q : ι → ℝ) : ℝ :=
  q ⬝ᵥ (A⁻¹ *ᵥ q)

def dualTrial (A : Matrix ι ι ℝ) (q x : ι → ℝ) : ℝ :=
  2 * (q ⬝ᵥ x) - x ⬝ᵥ (A *ᵥ x)

theorem inv_response {A : Matrix ι ι ℝ} (h : A.PosDef) (q : ι → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ q) = q := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec]

private theorem bilinear_symm {A : Matrix ι ι ℝ} (h : A.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have ht : A.transpose = A := by simpa [Matrix.IsHermitian] using h
  conv_lhs => rw [← ht]
  exact Matrix.dotProduct_transpose_mulVec A x y

/-- Completing the square identifies the gap exactly, not just its sign. -/
theorem exact_dual_gap {A : Matrix ι ι ℝ} (h : A.PosDef) (q x : ι → ℝ) :
    compliance A q - dualTrial A q x =
      (x - A⁻¹ *ᵥ q) ⬝ᵥ (A *ᵥ (x - A⁻¹ *ᵥ q)) := by
  let z := A⁻¹ *ᵥ q
  have e : A *ᵥ z = q := inv_response h q
  have sym : z ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ q := by rw [bilinear_symm h.isHermitian, e]
  change q ⬝ᵥ z - (2 * (q ⬝ᵥ x) - x ⬝ᵥ (A *ᵥ x)) = (x-z) ⬝ᵥ (A *ᵥ (x-z))
  rw [Matrix.mulVec_sub, e, sub_dotProduct, dotProduct_sub, dotProduct_sub, sym,
    dotProduct_comm x q, dotProduct_comm z q]
  ring

theorem trial_lower {A : Matrix ι ι ℝ} (h : A.PosDef) (q x : ι → ℝ) :
    dualTrial A q x ≤ compliance A q := by
  apply sub_nonneg.mp
  rw [exact_dual_gap h]
  simpa using h.posSemidef.dotProduct_mulVec_nonneg (x-A⁻¹ *ᵥ q)

/-- At the actual inverse solution the bound is attained. -/
theorem trial_attained {A : Matrix ι ι ℝ} (h : A.PosDef) (q : ι → ℝ) :
    dualTrial A q (A⁻¹ *ᵥ q) = compliance A q := by
  have e := exact_dual_gap h q (A⁻¹ *ᵥ q)
  simpa using (sub_eq_zero.mp (by simpa using e)).symm

theorem variational_max {A : Matrix ι ι ℝ} (h : A.PosDef) (q : ι → ℝ) :
    IsGreatest (Set.range (dualTrial A q)) (compliance A q) := by
  refine ⟨⟨A⁻¹ *ᵥ q, trial_attained h q⟩, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact trial_lower h q x

/-- Replacing a stiffness by a smaller one increases every static
susceptibility. No commutativity of the two matrices is assumed. -/
theorem compliance_antitone {A D : Matrix ι ι ℝ} (hA : A.PosDef)
    (hD : D.PosDef) (hAD : ∀ x : ι → ℝ, x ⬝ᵥ (D *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (q : ι → ℝ) : compliance A q ≤ compliance D q := by
  rw [← trial_attained hA]
  apply le_trans _ (trial_lower hD q (A⁻¹ *ᵥ q))
  unfold dualTrial
  linarith [hAD (A⁻¹ *ᵥ q)]

/-- A trial profile gives a lower bound on the compliance via the exact
matrix Cauchy–Schwarz inequality. -/
theorem rayleigh_lower {A : Matrix ι ι ℝ} (h : A.PosDef) (q x : ι → ℝ) :
    (x ⬝ᵥ q)^2 ≤ (x ⬝ᵥ (A *ᵥ x)) * compliance A q := by
  have b := h.star_dotProduct_mulVec_mul_le x (A⁻¹ *ᵥ q)
  simp only [star_trivial, inv_response h, compliance, pow_two] at *
  simpa only [dotProduct_comm (A⁻¹ *ᵥ q) q] using b

theorem diagonal_inverse_response (d : ι → ℝ) (hd : ∀ i, 0 < d i) (q : ι → ℝ) :
    (Matrix.diagonal d)⁻¹ *ᵥ q = fun i => q i / d i := by
  have hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  apply Matrix.mulVec_injective_of_det_ne_zero hD.det_pos.ne'
  ext i
  rw [inv_response hD, Matrix.mulVec_diagonal]
  field_simp [(hd i).ne']

theorem diagonal_compliance (d : ι → ℝ) (hd : ∀ i, 0 < d i) (q : ι → ℝ) :
    compliance (Matrix.diagonal d) q = ∑ i, (q i)^2 / d i := by
  rw [compliance, diagonal_inverse_response d hd]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  ring

theorem diagonal_upper {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hAD : ∀ x : ι → ℝ, ∑ i, d i * x i^2 ≤ x ⬝ᵥ (A *ᵥ x)) (q : ι → ℝ) :
    compliance A q ≤ ∑ i, (q i)^2 / d i := by
  rw [← diagonal_compliance d hd]
  apply compliance_antitone hA (Matrix.PosDef.diagonal hd)
  intro x
  calc
    _ = ∑ i, d i * x i^2 := by
      unfold dotProduct
      simp only [Matrix.mulVec_diagonal]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := hAD x

/-- A single site is an admissible trial vector even when the other
angular clearances are exponentially small. -/
theorem single_site_lower {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (q : ι → ℝ) (i : ι) :
    (q i)^2 ≤ A i i * compliance A q := by
  simpa using rayleigh_lower hA q (Pi.single i 1)

theorem uniform_lower {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (Fintype.card ι : ℝ)^2 ≤ (∑ i, ∑ j, A i j) * compliance A 1 := by
  simpa [dotProduct, Matrix.mulVec] using rayleigh_lower hA 1 (1 : ι → ℝ)

theorem uniform_upper {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hAD : ∀ x : ι → ℝ, ∑ i, d i * x i^2 ≤ x ⬝ᵥ (A *ᵥ x)) :
    compliance A 1 ≤ ∑ i, (d i)⁻¹ := by
  simpa using diagonal_upper hA d hd hAD (1 : ι → ℝ)

#print axioms variational_max
#print axioms single_site_lower
#print axioms uniform_upper
end AdS4CFT3.Twisted.CollectiveCompliance
