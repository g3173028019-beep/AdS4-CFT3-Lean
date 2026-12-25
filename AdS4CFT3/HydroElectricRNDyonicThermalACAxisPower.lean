import AdS4CFT3.HydroElectricRNBoundaryDualityContactGroup
import Mathlib.Tactic
/-!
# Real-frequency physical thermoelectric absorption identity

For arbitrary complex electric and thermal Fourier sources,
define real time-averaged power by the Hermitian pairing
Re(E* J + ζ* Q), with both Cartesian components. The
coordinate energy contact and chemical heat subtraction
are essential. The local magnetic and thermal-magnetic
contact curls do not change this dissipative power.

At purely imaginary nonzero Laplace frequency, the
coherent momentum/metric source contributions cancel
in the real part. Hodge invariance leaves exactly four
times the true electric representative optical absorption,
Re(σ)(|x|²+|y|²), in standard Maxwell units.
-/
noncomputable section
set_option maxHeartbeats 300000
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
open BoundaryDuality

def pairing (x y:ℂ):ℝ:=x.re*y.re+x.im*y.im
def thermalPower (Ex Ey Zx Zy Jx Jy Qx Qy:ℂ):ℝ:=
  pairing Ex Jx+pairing Ey Jy+pairing Zx Qx+pairing Zy Qy

theorem thermal_contact_power_invariance (m mq:ℝ) (Ex Ey Zx Zy Jx Jy Qx Qy:ℂ):
    thermalPower Ex Ey Zx Zy
      (Jx-(m:ℂ)*Zy) (Jy+(m:ℂ)*Zx)
      (Qx-(m:ℂ)*Ey-2*(mq:ℂ)*Zy) (Qy+(m:ℂ)*Ex+2*(mq:ℂ)*Zx)=
    thermalPower Ex Ey Zx Zy Jx Jy Qx Qy:=by
  simp [thermalPower,pairing,add_re,add_im,sub_re,sub_im,mul_re,mul_im]
  ring

lemma thermal_power_coordinate_reduce (μ c w:ℝ) (s x y Zx Zy:ℂ) (R:State):
    thermalPower
      (2*R.ex+2*(μ:ℂ)*(c:ℂ)*Zx) (2*R.ey+2*(μ:ℂ)*(c:ℂ)*Zy) Zx Zy
      (2*R.jx) (2*R.jy)
      (4*(μ:ℂ)*(x/s)+(w:ℂ)*(Zx/s)-2*(μ:ℂ)*(c:ℂ)*(2*R.jx))
      (4*(μ:ℂ)*(y/s)+(w:ℂ)*(Zy/s)-2*(μ:ℂ)*(c:ℂ)*(2*R.jy))=
      4*BoundaryDuality.work R+4*μ*(pairing Zx (x/s)+pairing Zy (y/s))+
        w*(pairing Zx (Zx/s)+pairing Zy (Zy/s)):=by
  simp [thermalPower,pairing,BoundaryDuality.work,add_re,add_im,sub_re,sub_im,mul_re,mul_im]
  ring

lemma axis_metric_power_cancellation (μ w:ℝ) {s:ℂ} (axis:s.re=0)
    (σ x y Zx Zy:ℂ):
    4*BoundaryDuality.work ⟨x,y,σ*x+(μ:ℂ)*(Zx/s),σ*y+(μ:ℂ)*(Zy/s)⟩+
      4*μ*(pairing Zx (x/s)+pairing Zy (y/s))+
      w*(pairing Zx (Zx/s)+pairing Zy (Zy/s))=
    4*σ.re*(normSq x+normSq y):=by
  simp [BoundaryDuality.work,pairing,add_re,add_im,mul_re,mul_im,Complex.div_re,Complex.div_im,
    axis,normSq_apply]
  ring

theorem true_axis_thermal_power (μ w m mq:ℝ) {c b:ℝ} (angle:c^2+b^2=1) {s:ℂ}
    (axis:s.re=0) (σ x y Zx Zy:ℂ):
    let R:=rotate c b ⟨x,y,σ*x+(μ:ℂ)*(Zx/s),σ*y+(μ:ℂ)*(Zy/s)⟩
    let Ex:=2*R.ex+2*(μ:ℂ)*(c:ℂ)*Zx
    let Ey:=2*R.ey+2*(μ:ℂ)*(c:ℂ)*Zy
    let Jx:=2*R.jx
    let Jy:=2*R.jy
    let Qx:=4*(μ:ℂ)*(x/s)+(w:ℂ)*(Zx/s)-2*(μ:ℂ)*(c:ℂ)*Jx
    let Qy:=4*(μ:ℂ)*(y/s)+(w:ℂ)*(Zy/s)-2*(μ:ℂ)*(c:ℂ)*Jy
    thermalPower Ex Ey Zx Zy
      (Jx-(m:ℂ)*Zy) (Jy+(m:ℂ)*Zx)
      (Qx-(m:ℂ)*Ey-2*(mq:ℂ)*Zy) (Qy+(m:ℂ)*Ex+2*(mq:ℂ)*Zx)=
    4*σ.re*(normSq x+normSq y):=by
  dsimp only
  rw [thermal_contact_power_invariance,thermal_power_coordinate_reduce,work_rotate angle]
  exact axis_metric_power_cancellation μ w axis σ x y Zx Zy

lemma axis_absorption_nonnegative {σ:ℂ} (p:0<σ.re) (x y:ℂ):
    0≤4*σ.re*(normSq x+normSq y):=by positivity [normSq_nonneg x,normSq_nonneg y]
lemma axis_absorption_strict {σ:ℂ} (p:0<σ.re) (x y:ℂ):
    0<4*σ.re*(normSq x+normSq y)↔x≠0∨y≠0:=by
  have P:0<4*σ.re:=by positivity
  rw [mul_pos_iff_of_pos_left P]
  constructor
  · intro z
    by_contra! E
    simp [E.1,E.2] at z
  · intro E
    rcases E with x0|y0
    · exact add_pos_of_pos_of_nonneg (normSq_pos.mpr x0) (normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr y0)

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
