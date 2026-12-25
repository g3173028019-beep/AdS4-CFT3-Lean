import AdS4CFT3.BulkBallMeasuredFirstLaw

/-!
# BF-stable scalar canonical energy in an off-center modular wedge

At fixed transverse position the cap ends at z=H. Although the actual
Klein–Gordon mass Δ(Δ−3) can be negative, the weighted energy density
is a nonnegative square plus a positive curvature term and an exact
radial boundary derivative. This retains the true cap weight H²−z².
It is a pointwise identity and does not discard the UV boundary term.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkBallGravity

def massEnergy (Δ H z f fz : ℝ) :=
  (H^2-z^2)/z^2*(fz^2+Δ*(Δ-3)*f^2/z^2)
def positiveEnergy (Δ H z f fz : ℝ) :=
  (H^2-z^2)/z^2*(fz-Δ*f/z)^2+2*Δ*f^2/z^2
def hardyFlux (Δ H : ℝ) (f : ℝ→ℝ) (z : ℝ) :=
  Δ*(H^2-z^2)*(f z)^2/z^3

theorem actual_hardy_derivative {f : ℝ→ℝ} {z v : ℝ} (Z : 0<z) (D : HasDerivAt f v z) (Δ H : ℝ) :
    HasDerivAt (hardyFlux Δ H f)
      (massEnergy Δ H z (f z) v-positiveEnergy Δ H z (f z) v) z := by
  have U:=hasDerivAt_id' z
  apply (((((U.fun_pow 2).const_sub (H^2)).const_mul Δ).fun_mul (D.fun_pow 2)).fun_div (U.fun_pow 3)
      (pow_ne_zero _ Z.ne')).congr_deriv
  unfold massEnergy positiveEnergy; field_simp [Z.ne']; ring

theorem bulk_square_nonnegative {Δ H z : ℝ} (d : 0≤Δ) (zp : 0≤z) (cap : z≤H) (f v : ℝ) :
    0≤positiveEnergy Δ H z f v := by
  have hd : 0≤H^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ zp cap 2)
  unfold positiveEnergy; positivity

theorem cap_flux_zero (Δ H : ℝ) (f : ℝ→ℝ) : hardyFlux Δ H f H=0 := by simp [hardyFlux]

#print axioms actual_hardy_derivative
end AdS4CFT3.BulkBallGravity
