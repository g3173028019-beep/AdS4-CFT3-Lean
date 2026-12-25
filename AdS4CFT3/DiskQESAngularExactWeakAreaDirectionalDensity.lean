import AdS4CFT3.DiskQESAngularWeakEnergyArea
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exact physical nonlinear area line derivative
The completed area density is the rationalized damped
square-root, not a quartic approximation. At each actual
physical t>0, differentiate its genuine two-component
Jacobi-weighted affine gradient line. The denominator
is the exact physical induced-area factor, and the
derivative has an integrable product envelope on bounded
line-parameter windows. This is the core for the exact
complete weak nonlinear RT/QES first variation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def actualAreaLineDensity (t r a v w s : ℝ):ℝ :=
  damped 1 t (((r+s*v)^2+(a+s*w)^2)/2)

def actualAreaLineForce (t r a v w s : ℝ):ℝ :=
  ((r+s*v)*v+(a+s*w)*w)/sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2))

theorem actual_area_line_density_derivative {t : ℝ} (T : 0<t) (r a v w s : ℝ):
    HasDerivAt (actualAreaLineDensity t r a v w) (actualAreaLineForce t r a v w s) s := by
  have A:∀x:ℝ,0≤((r+x*v)^2+(a+x*w)^2)/2:=fun _=>by positivity
  have E:actualAreaLineDensity t r a v w=
      fun x=>(sqrt (1+t^2*((r+x*v)^2+(a+x*w)^2))-1)/t^2:=by
    funext x
    unfold actualAreaLineDensity
    rw [physical_damped_one_rationalized T (A x)]
    congr 2 <;>ring
  rw [E]
  have R:HasDerivAt (fun x:ℝ=>r+x*v) v s:=by simpa using ((hasDerivAt_id s).mul_const v).const_add r
  have U:HasDerivAt (fun x:ℝ=>a+x*w) w s:=by simpa using ((hasDerivAt_id s).mul_const w).const_add a
  have P:0<1+t^2*((r+s*v)^2+(a+s*w)^2):=by positivity
  have D:=((((R.pow 2).add (U.pow 2)).const_mul (t^2)).const_add 1).sqrt P.ne'
  apply (D.sub_const 1 |>.div_const (t^2)).congr_deriv
  unfold actualAreaLineForce
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  change t^2*(2*(r+s*v)*v+2*(a+s*w)*w)/(2*sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2)))/t^2=
    ((r+s*v)*v+(a+s*w)*w)/sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2))
  field_simp [T.ne',(sqrt_pos.mpr P).ne'] <;>ring

theorem actual_area_line_force_bound (t r a v w s : ℝ) (S : |s|≤1):
    |actualAreaLineForce t r a v w s|≤(|r|+|v|)*|v|+(|a|+|w|)*|w| := by
  have H:0≤t^2*((r+s*v)^2+(a+s*w)^2):=by positivity
  have P:1≤sqrt (1+t^2*((r+s*v)^2+(a+s*w)^2)):=by
    calc
      (1:ℝ)=sqrt 1:=sqrt_one.symm
      _≤_:=sqrt_le_sqrt (le_add_of_nonneg_right H)
  unfold actualAreaLineForce
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le P)]
  have C:|((r+s*v)*v+(a+s*w)*w)|≤(|r|+|v|)*|v|+(|a|+|w|)*|w|:=by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have R:|r+s*v|≤|r|+|v|:=(abs_add_le _ _).trans (by
      rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right S (abs_nonneg v)])
    have A:|a+s*w|≤|a|+|w|:=(abs_add_le _ _).trans (by
      rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right S (abs_nonneg w)])
    exact add_le_add (mul_le_mul_of_nonneg_right R (abs_nonneg v)) (mul_le_mul_of_nonneg_right A (abs_nonneg w))
  exact (div_le_self (abs_nonneg _) P).trans C

#print axioms actual_area_line_density_derivative
#print axioms actual_area_line_force_bound
end AdS4CFT3.DiskQES.Angular
