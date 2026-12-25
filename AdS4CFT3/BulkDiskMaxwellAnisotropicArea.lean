import AdS4CFT3.BulkDiskRNLeadingEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The disk genuinely projects out the homogeneous spin-two shear

A general stationary boundary current is not brought to a purely
electric rest frame when its Lorentzian norm is null or spacelike.
The spatial FG metric can have shear. Contract the actual anisotropic
metric with the two vacuum-orthonormal hemisphere tangents, form the
2×2 Gram determinant, and integrate its parameter derivative around
the circle. The mixed entry is present but only quadratic; the two
diagonal spin-two harmonics vanish in the angular average.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkDiskModular.Maxwell.DiskShear

structure Plane where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def form (A : Plane) (x y X Y : ℝ) := A.xx*x*X+A.xy*(x*Y+y*X)+A.yy*y*Y
def iso (A : Plane) := (A.xx+A.yy)/2
def spin (A : Plane) := (A.xx-A.yy)/2
def shear (A : Plane) (θ : ℝ) := spin A*cos (2*θ)+A.xy*sin (2*θ)
def rr (A : Plane) (θ : ℝ) := form A (cos θ) (sin θ) (cos θ) (sin θ)
def pp (A : Plane) (θ : ℝ) := form A (-sin θ) (cos θ) (-sin θ) (cos θ)
def rp (A : Plane) (θ : ℝ) := form A (cos θ) (sin θ) (-sin θ) (cos θ)
def gram (A : Plane) (t θ η : ℝ) := (1+η*t^2*rr A θ)*(1+η*pp A θ)-(η*t*rp A θ)^2
def density (A : Plane) (t θ η : ℝ) := sqrt (gram A t θ η)/t^2
def readout (A : Plane) (t θ : ℝ) := (t^2*rr A θ+pp A θ)/(2*t^2)

theorem spin_decomposition (A : Plane) (θ : ℝ) :
    rr A θ=iso A+shear A θ ∧ pp A θ=iso A-shear A θ ∧
    rp A θ=A.xy*cos (2*θ)-spin A*sin (2*θ) := by
  have H:=sin_sq_add_cos_sq θ
  unfold rr pp rp form iso shear spin; rw [cos_two_mul,sin_two_mul]
  constructor
  · linear_combination (norm:=ring_nf) A.yy*H
  constructor
  · linear_combination (norm:=ring_nf) A.xx*H
  · linear_combination (norm:=ring_nf) -A.xy*H

theorem actual_area_readout (A : Plane) (t θ : ℝ) :
    HasDerivAt (density A t θ) (readout A t θ) 0 := by
  have I:=hasDerivAt_id' (0:ℝ)
  have S:=((((I.mul_const (t^2)).mul_const (rr A θ)).const_add 1).fun_mul
    ((I.mul_const (pp A θ)).const_add 1)).fun_sub (((I.mul_const t).mul_const (rp A θ)).fun_pow 2)
  have J : HasDerivAt (gram A t θ) (t^2*rr A θ+pp A θ) 0:=by
    apply S.congr_deriv; simp
  apply ((J.sqrt (by simp [gram])).div_const (t^2)).congr_deriv
  simp [gram,readout]; ring

def angularPrimitive (A : Plane) (t θ : ℝ) :=
  ((1+t^2)*iso A*θ+(t^2-1)*(spin A*sin (2*θ)/2-A.xy*cos (2*θ)/2))/(2*t^2)

theorem true_angular_integral (A : Plane) (t : ℝ) :
    (∫θ in (0:ℝ)..2*π,readout A t θ)=2*π*((1+t^2)*iso A/(2*t^2)) := by
  have D (θ : ℝ) : HasDerivAt (angularPrimitive A t) (readout A t θ) θ := by
    let I:=hasDerivAt_id' θ
    have C:=(I.const_mul 2)
    apply (((I.const_mul ((1+t^2)*iso A)).fun_add
      (((((C.sin.const_mul (spin A)).div_const 2).fun_sub ((C.cos.const_mul A.xy).div_const 2))).const_mul (t^2-1))).div_const (2*t^2)).congr_deriv
    unfold readout; rw [(spin_decomposition A θ).1,(spin_decomposition A θ).2.1]; unfold shear; ring
  have C : Continuous (readout A t) := by unfold readout rr pp form; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ) (C.intervalIntegrable _ _)]
  unfold angularPrimitive; rw [show 2*(2*π)=2*π+2*π by ring,cos_add_two_pi,sin_add_two_pi]
  simp; ring

theorem density_spin_projection (A : Plane) (t : ℝ) :
    (∫θ in (0:ℝ)..2*π,deriv (density A t θ) 0)=2*π*((1+t^2)*iso A/(2*t^2)) := by
  convert true_angular_integral A t using 1
  apply intervalIntegral.integral_congr; intro θ _; exact (actual_area_readout A t θ).deriv

#print axioms actual_area_readout
#print axioms density_spin_projection
end AdS4CFT3.BulkDiskModular.Maxwell.DiskShear
