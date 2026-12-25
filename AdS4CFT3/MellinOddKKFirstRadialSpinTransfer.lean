import Mathlib.Tactic
/-!
# A common spin-dependent transfer function for the first radial wave

Divide each first-excited primary by the leading primary of the
*same* spin, not by the one of the next higher spin. The six rational
expressions exposed through J=10 collapse to one function of J and p.
The purely algebraic identity below holds with continuous J as well;
only its separately attached integer-spin cells are CFT results.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
def transfer (J p : ℚ) : ℚ :=
  2*(p-1)*(p+2)*(p+2*J)*((2*J+3)*p+2*J^2+10*J+10)/
    ((2*J+3)*p*(p+2*J+1)*(2*p+2*J+7))

def difference (J p : ℚ) : ℚ :=
  -p^3+(8*J^2+2*J-13)*p^2+8*(J^3+2*J^2-3*J-5)*p-16*J*(J^2+5*J+5)
def norm (J p : ℚ) : ℚ := (2*J+3)*p*(p+2*J+1)*(2*p+2*J+7)

theorem norm_pos {J p : ℚ} (hJ : 0 ≤ J) (hp : 0 < p) : 0 < norm J p := by
  unfold norm;positivity
theorem reduced {J p : ℚ} (hJ : 0 ≤ J) (hp : 0 < p) :
    transfer J p - p = difference J p / norm J p := by
  unfold transfer difference norm
  field_simp (disch:=positivity)
  ring

theorem transfer_pos {J p : ℚ} (hJ : 0 ≤ J) (hp : 1 < p) : 0 < transfer J p := by
  unfold transfer
  have z : 0 < p := by linarith
  positivity

theorem sign_above {J p : ℚ} (hJ : 0 ≤ J) (hp : 0 < p) :
    p < transfer J p ↔ 0 < difference J p := by
  rw [←sub_pos,reduced hJ hp,div_pos_iff_of_pos_right (norm_pos hJ hp)]

theorem sign_below {J p : ℚ} (hJ : 0 ≤ J) (hp : 0 < p) :
    transfer J p < p ↔ difference J p < 0 := by
  rw [←sub_neg,reduced hJ hp,div_lt_iff₀ (norm_pos hJ hp),zero_mul]

/-- Leading discrepancy below the scalar factorized ansatz is universal
at fixed finite spin up to the simple spin prefactor. -/
def reciprocal (J t : ℚ) : ℚ :=
  (-1+(8*J^2+2*J-13)*t+8*(J^3+2*J^2-3*J-5)*t^2-16*J*(J^2+5*J+5)*t^3)/
    ((2*J+3)*(1+(2*J+1)*t)*(2+(2*J+7)*t))
theorem reciprocal_eq {J p : ℚ} (hJ : 0 ≤ J) (hp : 0 < p) :
    transfer J p - p = reciprocal J p⁻¹ := by
  rw [reduced hJ hp]
  unfold difference norm reciprocal
  field_simp (disch:=positivity)
  ring
theorem reciprocal_zero {J : ℚ} (hJ : 0 ≤ J) : reciprocal J 0 = -1/(2*(2*J+3)) := by
  unfold reciprocal
  ring
open Filter
open scoped Topology
theorem sharp_limit {J : ℚ} (hJ : 0 ≤ J) :
    Tendsto (fun p : ℚ=>transfer J p-p) atTop (𝓝 (-1/(2*(2*J+3)))) := by
  have C : ContinuousAt (reciprocal J) 0 := by
    unfold reciprocal
    fun_prop (disch:=first | positivity | ring_nf <;> positivity)
  have T:=C.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℚ))
  rw [reciprocal_zero hJ] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℚ)] with p hp
  exact (reciprocal_eq hJ hp).symm

#print axioms sharp_limit
end AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
