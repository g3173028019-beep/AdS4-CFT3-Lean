import AdS4CFT3.HydroElectricRNDyonicMembraneMatrix
/-!
# Clean open-circuit, neutral obstruction and entropy at finite magnetic field

The source is ζ=−∇T/T. A fixed-electric-field heat response barκ and
a zero-electric-current heat response κ are inequivalent. At n=0 the
zero-current experiment is not attainable for a nonzero thermal drive:
one cannot infer the neutral result by cancellation of a density factor.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCExperiment
open Stationary Membrane

def channel (d h:ℝ) (w:ℂ):ℂ:=(d:ℂ)*w+(h:ℂ)*rot w
def kLong (s T n b:ℝ):ℝ:=s^2*T/resistance n b
def kHallBar (s T n b:ℝ):ℝ:=s^2*T*n/(b*resistance n b)
def kHall (s T n b:ℝ):ℝ:= -s^2*T*b/(n*resistance n b)
def seebeck (s n:ℝ):ℝ:=s/n
def innerPlane (v w:ℂ):ℝ:=v.re*w.re+v.im*w.im

theorem fixed_electric {b:ℝ} (bn:b≠0) (s T n:ℝ) (Z:ℂ):
    thermalMatrix s T n b 0 Z=(T:ℂ)*channel (kLong s T n b) (kHallBar s T n b) Z:=by
  unfold thermalMatrix channel kLong kHallBar rot;push_cast
  field_simp [Complex.ofReal_ne_zero.mpr bn,Complex.ofReal_ne_zero.mpr (positive_resistance bn n).ne'] <;>ring

theorem open_voltage {n b:ℝ} (nn:n≠0) (bn:b≠0) (s T:ℝ) (E Z:ℂ):
    electricMatrix s T n b E Z=0 ↔ E= -(T:ℂ)*seebeck s n*Z:=by
  have h:=Complex.ofReal_ne_zero.mpr nn;have B:=Complex.ofReal_ne_zero.mpr bn
  unfold electricMatrix seebeck rot;push_cast
  constructor
  · intro H;field_simp [h,B] at H ⊢
    linear_combination (norm:=ring) Complex.I*H + ((n:ℂ)*E+(T:ℂ)*s*Z)*Complex.I_sq
  · intro H;rw [H];field_simp [h,B] <;>ring

theorem zero_current_heat {n b:ℝ} (nn:n≠0) (bn:b≠0) (s T:ℝ) (E Z:ℂ) (j:electricMatrix s T n b E Z=0):
    thermalMatrix s T n b E Z=(T:ℂ)*channel (kLong s T n b) (kHall s T n b) Z:=by
  rw [(open_voltage nn bn s T E Z).mp j]
  unfold thermalMatrix channel kLong kHall seebeck rot
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr nn,Complex.ofReal_ne_zero.mpr bn,
    Complex.ofReal_ne_zero.mpr (positive_resistance bn n).ne']
  unfold resistance;push_cast;ring

theorem neutral_obstruction {s T b:ℝ} (sp:0<s) (tp:0<T) (bn:b≠0) (E Z:ℂ):
    electricMatrix s T 0 b E Z=0 ↔ Z=0:=by
  have nn:=Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero tp.ne' sp.ne') bn)
  simp [electricMatrix,rot,tp.ne',sp.ne',bn,Complex.I_ne_zero]

theorem bilinear (a:ℝ) (u v w:ℂ):innerPlane u v=innerPlane v u ∧
    innerPlane (u+v) w=innerPlane u w+innerPlane v w ∧
    innerPlane ((a:ℂ)*u) w=a*innerPlane u w ∧ innerPlane (rot u) v= -innerPlane u (rot v):=by
  refine ⟨?_,?_,?_,?_⟩ <;>simp [innerPlane,rot,Complex.mul_re,Complex.mul_im] <;>ring

theorem heat_production (s T n b:ℝ) (E Z v:ℂ) (H:balanced s T n b E Z v):
    innerPlane (ohm n b E v) E+innerPlane (heat s T v) Z=Complex.normSq (E+(b:ℂ)*rot v):=by
  have x:=congrArg Complex.re H;have y:=congrArg Complex.im H
  unfold balanced ohm lorentz rot at x y;unfold ohm lorentz heat innerPlane rot
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.zero_re,Complex.zero_im,Complex.normSq_apply] at *
  linear_combination (norm:=ring) v.re*x+v.im*y

theorem dissipation {b:ℝ} (bn:b≠0) (s T n:ℝ) (E Z:ℂ):
    let v:=velocity s T n b E Z
    innerPlane (electricMatrix s T n b E Z) E+innerPlane (thermalMatrix s T n b E Z) Z=
      s^2*T^2/resistance n b*Complex.normSq Z:=by
  dsimp only;unfold innerPlane electricMatrix thermalMatrix rot
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.normSq_apply]
  ring

theorem strict_thermal_dissipation {s T b:ℝ} (sp:0<s) (tp:0<T) (bn:b≠0) (n:ℝ) (E Z:ℂ):
    0 < innerPlane (electricMatrix s T n b E Z) E+innerPlane (thermalMatrix s T n b E Z) Z ↔ Z≠0:=by
  rw [dissipation bn];have c:0<s^2*T^2/resistance n b:=div_pos (mul_pos (sq_pos_of_pos sp) (sq_pos_of_pos tp)) (positive_resistance bn n)
  rw [mul_pos_iff_of_pos_left c,Complex.normSq_pos]

theorem magnetic_reciprocity (s T n b:ℝ):
    kLong s T n (-b)=kLong s T n b ∧ kHallBar s T n (-b)= -kHallBar s T n b ∧ kHall s T n (-b)= -kHall s T n b:=by
  have r:resistance n (-b)=resistance n b:=by simp [resistance]
  simp only [kLong,kHallBar,kHall,r,neg_mul,mul_neg,div_neg,neg_div,neg_neg,true_and,and_self]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCExperiment
