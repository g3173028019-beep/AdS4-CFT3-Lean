import AdS4CFT3.MellinOddKKSpinChargeLimits
/-!
# Physical large-spin/large-KK-charge crossover of the odd 22pp Einstein primary

The factored sign, tensor coefficient, and `2^p p²` growth come from the
actual two crossed Einstein contours. Only their relative suppression is taken
to a scaling limit. The result is a *primary*, not a large-charge asymptotic
for a bare angular source. Its physical range is the leading radial shell
and even spin with p=2b+3. It does not assert a uniform radial asymptotic.
-/
namespace AdS4CFT3.MellinOddKKPrimaryExactProfile
open Finset Filter Real
open MellinOddKKWallisEnvelope (amp box shape)
open scoped Topology
noncomputable section

/-- Form fixed by the actual odd-charge contour. We repeat the closed
expression as a standalone check, independently of the prior dependency
closure. The tiny companion bridge identifies this exact expression with
the archive's weighted primary under its collinear expansion. -/
def R : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n+1, z => (z+n)*R n z

def C (b j : ℕ) : ℚ :=
  (-1:ℚ)^(b+3)*16*2^(2*b+3)*(2*(b:ℚ)+3)^2*R (b+1) (j+1/2)/R (b+1) (j+1)

/-- Tensor normalization, identical to that of the exact coefficient. -/
def normalization (b : ℕ) : ℚ :=
  (-1:ℚ)^(b+3)*16*2^(2*b+3)*(2*(b:ℚ)+3)^2

theorem normalization_ne (b : ℕ) : normalization b ≠ 0 := by
  unfold normalization
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by positivity))

/-- The actual growing Pochhammer in both labels, not a guessed joint
asymptotic to the individual gamma functions. -/
theorem half_ratio (j n : ℕ) :
    ((R n (j+1/2) / R n (j+1) : ℚ):ℝ) = amp j n := by
  induction n with
  | zero => simp [R, amp]
  | succ n ih =>
    rw [R, R, amp, ←ih]
    push_cast
    unfold MellinOddKKWallisEnvelope.step
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem exact_ratio (b j : ℕ) : ((C b j / normalization b : ℚ):ℝ) = amp j (b+1) := by
  rw [←half_ratio]
  norm_cast
  unfold C
  change (normalization b * R (b+1) (j+1/2)/R (b+1) (j+1))/normalization b = _
  field_simp [normalization_ne] <;> push_cast <;> ring

/-- Nonasymptotic squared-amplitude bounds, even at spin zero. -/
theorem finite_coefficient (b j : ℕ) :
    box (1/4) j (b+1) ≤ ((C b j / normalization b : ℚ):ℝ)^2 ∧
    ((C b j / normalization b : ℚ):ℝ)^2 ≤ box (1/3) j (b+1) := by
  rw [exact_ratio]; exact MellinOddKKWallisEnvelope.envelope ..

/-- Finite relative error of the explicitly charge-resolved observable:
for all b the squared-amplitude approximation is accurate to `1/(3J)`. -/
theorem relative (b j : ℕ) (hj : 0 < j) :
    0 ≤ ((C b j / normalization b : ℚ):ℝ)^2/shape j (b+1)-1 ∧
    ((C b j / normalization b : ℚ):ℝ)^2/shape j (b+1)-1 ≤ 1/(3*(j:ℝ)) := by
  rw [exact_ratio]; exact MellinOddKKWallisEnvelope.uniform_error hj _

/-- Two-label primary scaling. As (b+1)/J → t, the physical even-spin
normalization saturates at the bulk-calculated factor `1/sqrt(1+t)`. -/
theorem continuum {b ℓ : ℕ → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hJ : Tendsto (fun k => 2*ℓ k) atTop atTop)
    (h : Tendsto (fun k => ((b k+1:ℕ):ℝ) / ((2*ℓ k:ℕ):ℝ)) atTop (𝓝 t))
: Tendsto (fun k => ((C (b k) (2*ℓ k) / normalization (b k) : ℚ):ℝ))
      atTop (𝓝 (sqrt (1/(1+t)))) := by
  simpa only [exact_ratio] using MellinOddKKSpinChargeLimits.amp_at_ratio (n:=fun k=>b k+1) ht hJ h

/-- At any fixed odd charge, taking spin high loses all suppression. -/
theorem spin_first (b : ℕ) :
    Tendsto (fun j => ((C b (2*j) / normalization b : ℚ):ℝ)) atTop (𝓝 1) := by
  simp only [exact_ratio]
  exact (MellinOddKKSpinChargeLimits.spin_first (b+1)).comp
    (tendsto_atTop_mono (fun j:ℕ => show j≤2*j by omega) tendsto_id)

/-- At fixed even spin the large-charge normalization instead vanishes. -/
theorem charge_first (j : ℕ) :
    Tendsto (fun b => ((C b (2*j) / normalization b : ℚ):ℝ)) atTop (𝓝 0) := by
  simp only [exact_ratio]
  exact (MellinOddKKSpinChargeLimits.charge_first (2*j)).comp (tendsto_add_atTop_nat 1)

#print axioms finite_coefficient
#print axioms continuum
end
end AdS4CFT3.MellinOddKKPrimaryExactProfile
