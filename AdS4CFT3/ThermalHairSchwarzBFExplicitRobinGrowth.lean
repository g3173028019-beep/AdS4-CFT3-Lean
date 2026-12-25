import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# An elementary genuine growing BF scalar on the unit hyperbolic black hole

Take R=1, angular eigenvalue λ=1/4, and growth exponent z=1.
The zero-balanced Gauss function reduces to -log(1-x)/x; its ordinary
scalar wave is 2 log(r)/(sqrt(r)*sqrt(r²-1)). In the standard BF master
variables Y=r^(3/2)φ and P=(f/r)Y′, the functions below exactly solve the
radial equations on the entire actual exterior. The BF boundary and
future regularity are checked separately. The angular eigenvalue is
conditional on having that harmonic; not every compact hyperbolic
surface is asserted to have eigenvalue 1/4.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
open Real Set Filter
open scoped Topology

def f (r : ℝ) :=r^2-1
def root (r : ℝ) :=sqrt (f r)
def master (r : ℝ) :=2*r*log r/root r
def push (r : ℝ) :=2*root r/r-2*log r/(r*root r)
def scalar (r : ℝ) :=2*log r/(sqrt r*root r)
def scalarNormal (r : ℝ) :=r*sqrt r*push r-(3/2)*r*f r*scalar r

theorem background_pos {r : ℝ} (h : 1<r) : 0<r ∧ 0<f r ∧ 0<root r :=by
  have rp:0<r:=by linarith
  have fp:0<f r:=by dsimp [f];nlinarith
  exact ⟨rp,fp,sqrt_pos.mpr fp⟩

theorem root_jet {r : ℝ} (h : 1<r) : HasDerivAt root (r/root r) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have F:HasDerivAt f (2*r) r:=by
    apply (((hasDerivAt_id' r).fun_pow 2).sub_const 1).congr_deriv;ring
  apply ((Real.hasDerivAt_sqrt fp.ne').comp r F).congr_deriv
  change 1/(2*root r)*(2*r)=_;field_simp [tp.ne']

theorem master_jet {r : ℝ} (h : 1<r) :
    HasDerivAt master (2/root r-2*log r/(root r)^3) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have x:=hasDerivAt_id' r
  have l:=Real.hasDerivAt_log rp.ne'
  have sq:root r^2=f r:=Real.sq_sqrt fp.le
  convert (((x.fun_mul l).const_mul 2).fun_div (root_jet h) tp.ne') using 1
  · funext t;dsimp [master];ring
  · field_simp [rp.ne',tp.ne']
    rw [sq];dsimp [f];ring

theorem actual_master_field {r : ℝ} (h : 1<r) : HasDerivAt master (r/f r*push r) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have sq:root r^2=f r:=Real.sq_sqrt fp.le
  apply (master_jet h).congr_deriv
  dsimp [push]
  rw [←sq]
  field_simp [rp.ne',tp.ne'] <;> ring

theorem actual_master_momentum {r : ℝ} (h : 1<r) :
    HasDerivAt push ((1/(r*f r)+1/r^3)*master r) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have sq:root r^2=f r:=Real.sq_sqrt fp.le
  have x:=hasDerivAt_id' r
  have t:=root_jet h
  have l:=Real.hasDerivAt_log rp.ne'
  have a:=((t.const_mul 2).fun_div x rp.ne')
  have b:=((l.const_mul 2).fun_div (x.fun_mul t) (mul_ne_zero rp.ne' tp.ne'))
  apply (a.fun_sub b).congr_deriv
  dsimp [master];rw [←sq]
  field_simp [rp.ne',tp.ne']
  rw [sq]
  dsimp [f]
  ring

theorem actual_scalar_from_master {r : ℝ} (h : 1<r) :
    master r=r*sqrt r*scalar r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  unfold master scalar
  field_simp [tp.ne',(sqrt_pos.mpr rp).ne']

theorem nonzero_exterior {r : ℝ} (h : 1<r) : 0<scalar r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  unfold scalar
  exact div_pos (mul_pos (by norm_num) (log_pos h)) (mul_pos (sqrt_pos.mpr rp) tp)

#print axioms actual_master_field
#print axioms actual_master_momentum
#print axioms nonzero_exterior
end AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
