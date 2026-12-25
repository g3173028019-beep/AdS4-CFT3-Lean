import AdS4CFT3.MellinProtectedDerivativeTreeFrame
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# Derive the dimensionless D⁶R⁴ rows and the absolute leading coefficient

The bulk input is the ratio of the 11d D⁶R⁴ and R⁴ protected
amplitudes, only stu/1280. The relative orientation of the contact
symbols is positive in this ratio: both share the same external
kinematic convention. No value of B₇ is used in normalizing it.
-/
namespace AdS4CFT3.MellinProtectedDerivativeUnits
open Real
open MellinProtectedDerivativeTreeFrame (flatReduced)
noncomputable section
def rUnit (k:ℝ):ℝ:=2^(1/3:ℝ)/(3^(2/3:ℝ)*π^(8/3:ℝ)*k^(2/3:ℝ))
def dUnit (k:ℝ):ℝ:=6^(2/3:ℝ)/(π^(10/3:ℝ)*k^(4/3:ℝ))
def radius (k:ℝ):ℝ:=(2^11/(3*π*k))^(2/3:ℝ)

theorem cube {x:ℝ} (hx:0≤x) (m:ℕ):(x^((m:ℝ)/3))^3=x^m:=by
  rw [←Real.rpow_mul_natCast hx,show ((m:ℝ)/3)*↑(3:ℕ)=m by push_cast;ring,Real.rpow_natCast]

theorem cube1 {x:ℝ} (hx:0≤x):(x^(1/3:ℝ))^3=x^1:=by simpa only [Nat.cast_one] using (cube hx 1)
theorem cube2 {x:ℝ} (hx:0≤x):(x^(2/3:ℝ))^3=x^2:=by simpa only [Nat.cast_ofNat] using (cube hx 2)
theorem cube4 {x:ℝ} (hx:0≤x):(x^(4/3:ℝ))^3=x^4:=by simpa only [Nat.cast_ofNat] using (cube hx 4)
theorem cube8 {x:ℝ} (hx:0≤x):(x^(8/3:ℝ))^3=x^8:=by simpa only [Nat.cast_ofNat] using (cube hx 8)
theorem cube10 {x:ℝ} (hx:0≤x):(x^(10/3:ℝ))^3=x^10:=by simpa only [Nat.cast_ofNat] using (cube hx 10)

theorem from_geometry (k:ℝ) (hk:0<k):rUnit k*radius k=(128/9)*dUnit k:=by
  apply (pow_left_inj₀ (by unfold rUnit radius;positivity)
    (by unfold dUnit;positivity) (by decide:3≠0)).1
  unfold rUnit dUnit radius
  simp only [mul_pow,div_pow]
  rw [cube1 (x:=2) (by norm_num),cube2 (x:=3) (by norm_num),
    cube8 pi_nonneg,cube2 hk.le,cube2 (x:=2^11/(3*π*k)) (by positivity),
    cube2 (x:=6) (by norm_num),cube10 pi_nonneg,cube4 hk.le]
  field_simp <;> ring

theorem gamma_penedones:
    2^3*Gamma (15/2)/Gamma (9/2)=1287:=by
  have H:Gamma (9/2)≠0:=(Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (15/2:ℝ)=13/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (13/2:ℝ)=11/2+1 by norm_num,Gamma_add_one (by norm_num),
    show (11/2:ℝ)=9/2+1 by norm_num,Gamma_add_one (by norm_num)]
  field_simp <;> ring

def fromAmplitude (k:ℝ):ℝ:=(1120*rUnit k)*(2^3*Gamma (15/2)/Gamma (9/2))*(1/1280)*radius k

theorem absolute_top (k:ℝ) (hk:0<k):fromAmplitude k=16016*dUnit k:=by
  rw [fromAmplitude,gamma_penedones]
  linear_combination 1120*1287/1280*(from_geometry k hk)

def short1:ℝ:= -4096*2^(2/3:ℝ)*((2-1)*2*(2+1))*(23*2*(2+2)-104)/
  (45*3^(1/3:ℝ)*π^(10/3:ℝ))
def short2:ℝ:= -65536*(2/3:ℝ)^(1/3:ℝ)/(3*π^(10/3:ℝ))
def mass1:ℝ:= -8*(2*π)^(2/3:ℝ)/3^(4/3:ℝ)
def mass2:ℝ:= -4*(2*π^2/3)^(1/3:ℝ)/3

/-- Cube both *positive* magnitudes to compare fractional powers.
The signs of these independent localization terms are then restored. -/
private theorem same_negative {x y:ℝ} (hx:x≤0) (hy:y≤0) (eqn:x^3=y^3):x=y:=by
  have z:(-x)^3=(-y)^3:=by linear_combination -eqn
  have F: -x= -y:=(pow_left_inj₀ (by linarith) (by linarith) (by decide:3≠0)).1 z
  linarith

theorem sphere_short_rows:
    short1=(-131072/9)*dUnit 1 ∧ short2=(-131072/9)*dUnit 2:=by
  constructor
  · apply (show Odd (3:ℕ) by decide).pow_injective
    unfold short1 dUnit
    simp only [mul_pow,div_pow,one_rpow,one_pow,mul_one]
    rw [cube2 (x:=2) (by norm_num),cube1 (x:=3) (by norm_num),
      cube10 pi_nonneg,cube2 (x:=6) (by norm_num)]
    ring
  · apply (show Odd (3:ℕ) by decide).pow_injective
    unfold short2 dUnit
    simp only [mul_pow,div_pow]
    rw [cube1 (x:=2/3) (by norm_num),cube10 pi_nonneg,
      cube2 (x:=6) (by norm_num),cube4 (x:=2) (by norm_num)]
    ring

theorem sphere_mass_rows:
    mass1=(-8/9)*π^4*dUnit 1 ∧ mass2=(-8/9)*π^4*dUnit 2:=by
  constructor
  · apply (show Odd (3:ℕ) by decide).pow_injective
    unfold mass1 dUnit
    simp only [mul_pow,div_pow,one_rpow,one_pow,mul_one]
    rw [cube2 (x:=2*π) (by positivity),cube4 (x:=3) (by norm_num),
      cube2 (x:=6) (by norm_num),cube10 pi_nonneg]
    field_simp <;> ring
  · apply (show Odd (3:ℕ) by decide).pow_injective
    unfold mass2 dUnit
    simp only [mul_pow,div_pow]
    rw [cube1 (x:=2*π^2/3) (by positivity),cube2 (x:=6) (by norm_num),
      cube10 pi_nonneg,cube4 (x:=2) (by norm_num)]
    field_simp <;> ring

#print axioms absolute_top
#print axioms sphere_mass_rows
end
end AdS4CFT3.MellinProtectedDerivativeUnits
