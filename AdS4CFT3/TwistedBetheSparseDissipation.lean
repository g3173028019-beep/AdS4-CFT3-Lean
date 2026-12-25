import AdS4CFT3.TwistedBetheWallTransfer
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-!
# The self-excised Bethe matrix is invertible

Deleting every diagonal edge destroys the hypothesis of strict
dissipativity on the *complete* graph used in older Jacobian bounds.
Connectivity is not a replacement hypothesis: for two colors the cut
graph splits into two disconnected components. The signed node-work
identity instead kills currents on every **active** edge, and the
nonzero level then pins each node separately. This also treats arbitrary
edge masks and the rank-one empty graph.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Complex Matrix Finset
open scoped Matrix ComplexConjugate

def activeDissipative {N : ℕ} (g : Fin N → Fin N → ℂ) : Prop :=
  ∀ i j, g i j = 0 ∨ 0 < -(g i j).im

private theorem edgePower (x y a : ℂ) :
    (conj x * (a * (y-x))).im - (conj y * (a * (y-x))).im =
      -a.im * ‖y-x‖^2 := by
  have E : conj x * (a*(y-x)) - conj y * (a*(y-x)) =
      -a * (Complex.normSq (y-x) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sub]
    ring
  rw [←Complex.sub_im, E, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, Complex.neg_im, Complex.normSq_eq_norm_sq]

private theorem levelPower (k : ℝ) (x : ℂ) :
    (conj x * ((k:ℂ)*x)).im=0 := by
  rw [show conj x * ((k:ℂ)*x)=(k:ℂ)*(conj x*x) by ring,
    ←Complex.normSq_eq_conj_mul_self, ←Complex.ofReal_mul, Complex.ofReal_im]

/-- Exact imaginary power on the signed gauge nodes. -/
theorem signed_edge_work {N : ℕ} (k : ℝ) (g : Fin N → Fin N → ℂ) (x : Point N) :
    ∑ i, ∑ j, (-(g i j).im * ‖x (high j)-x (low i)‖^2) =
      (∑ i, (conj (x (low i)) * ((jMatrix (k:ℂ) g) *ᵥ x) (low i)).im) -
      ∑ j, (conj (x (high j)) * ((jMatrix (k:ℂ) g) *ᵥ x) (high j)).im := by
  have e (i j : Fin N) := edgePower (x (low i)) (x (high j)) (g i j)
  simp_rw [← e, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j =>
    (conj (x (high j)) * (g i j * (x (high j)-x (low i)))).im)]
  simp only [jac_action, tangent, low, high, mul_add, Complex.add_im, Finset.mul_sum,
    Complex.im_sum, levelPower, zero_add]

private theorem null_dissipation {N : ℕ} (k : ℝ) (g : Fin N → Fin N → ℂ) (x : Point N)
    (h : jMatrix (k:ℂ) g *ᵥ x = 0) :
    ∑ i, ∑ j, (-(g i j).im * ‖x (high j)-x (low i)‖^2) = 0 := by
  rw [signed_edge_work, h]
  simp

theorem sparse_regular {N : ℕ} {k : ℝ} (hk : k ≠ 0) {g : Fin N → Fin N → ℂ}
    (hg : activeDissipative g) : (jMatrix (k:ℂ) g).det ≠ 0 := by
  intro singular
  obtain ⟨x,nz,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let E (i j : Fin N) := -(g i j).im * ‖x (high j)-x (low i)‖^2
  have pos (i j : Fin N) : 0 ≤ E i j := by
    rcases hg i j with z | p
    · simp [E,z]
    · exact mul_nonneg p.le (sq_nonneg _)
  have sumZero : ∑ i, ∑ j, E i j = 0 := null_dissipation k g x kernel
  have currents (i j : Fin N) : g i j * (x (high j)-x (low i)) = 0 := by
    rcases hg i j with z | p
    · simp [z]
    · have row : E i j ≤ ∑ l,E i l := single_le_sum (fun l _ => pos i l) (mem_univ j)
      have total : (∑ l,E i l) ≤ ∑ m,∑ l,E m l :=
        single_le_sum (fun m _ => sum_nonneg (fun l _ => pos m l)) (mem_univ i)
      have cutoff := row.trans (total.trans_eq sumZero)
      have diff : ‖x (high j)-x (low i)‖^2 ≤ 0 :=
        nonpos_of_mul_nonpos_right cutoff p
      have di : x (high j)-x (low i) = 0 := by
        apply norm_eq_zero.mp
        nlinarith [norm_nonneg (x (high j)-x (low i))]
      rw [di,mul_zero]
  apply nz
  funext u
  have eq := congrFun kernel u
  rw [jac_action] at eq
  have hkc : (k:ℂ)≠0 := by exact_mod_cast hk
  cases u <;> simpa [tangent,currents,hkc] using eq

theorem mask_regular {N : ℕ} {k : ℝ} (hk : k≠0) {g : Fin N → Fin N → ℂ}
    (hg : activeDissipative g) (mask : Fin N → Fin N → Bool) :
    (jMatrix (k:ℂ) (fun i j => if mask i j then g i j else 0)).det ≠ 0 := by
  apply sparse_regular hk
  intro i j
  by_cases m : mask i j = true
  · simpa [m] using hg i j
  · simp [m]

theorem excised_regular {N : ℕ} {k : ℝ} (hk : k≠0) {g : Fin N → Fin N → ℂ}
    (hg : ∀ i j, i≠j → 0 < -(g i j).im) :
    (jMatrix (k:ℂ) (removeSelf g)).det ≠ 0 := by
  apply sparse_regular hk
  intro i j
  by_cases e : i=j
  · left; simp [removeSelf,e]
  · right; simpa [removeSelf,e] using hg i j e

theorem dissipative_wall_transfer {N : ℕ} {k : ℝ} (hk : k≠0) (g : Fin N → Fin N → ℂ)
    (hg : ∀ i j, i≠j → 0 < -(g i j).im) :
    (jMatrix (k:ℂ) g).det = (jMatrix (k:ℂ) (removeSelf g)).det *
      (1 + Matrix.diagonal (fun i => g i i) *
        wallTransfer (jMatrix (k:ℂ) (removeSelf g))).det :=
  actual_wall_transfer _ _ (excised_regular hk hg)

#print axioms sparse_regular
#print axioms dissipative_wall_transfer
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
