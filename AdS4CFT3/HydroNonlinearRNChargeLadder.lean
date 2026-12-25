import AdS4CFT3.HydroNonlinearRNBiasDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A closed recurrence for all nonlinear electric cumulants

The fourth charge cumulant is a single inverse fifth power of the
horizon discriminant. Its logarithmic derivative obeys a first-order
equation with polynomial coefficients. Differentiation of that actual
equation produces a three-term recurrence valid at every real bias,
including the exactly neutral black brane.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Set Filter
open scoped Topology ContDiff
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

def ladder (n : ℕ) := iteratedDeriv n charge4
def discriminant (x : ℝ) := scale^2+3*x^2

theorem discriminant_positive (x : ℝ) : 0<discriminant x := by
  unfold discriminant; have :=scale_pos; positivity

theorem charge4_smooth : ContDiff ℝ ∞ charge4 := by
  have h:ContDiff ℝ ∞ disc := by
    unfold disc; apply ContDiff.sqrt (by fun_prop)
    exact fun x=>(discriminant_positive x).ne'
  unfold charge4
  apply ContDiff.div (by fun_prop) (contDiff_const.mul (h.pow 5))
  exact fun x=>mul_ne_zero (by norm_num) (pow_ne_zero _ (disc_pos x).ne')

theorem ladder_derivative (n : ℕ) (x : ℝ) : HasDerivAt (ladder n) (ladder (n+1) x) x := by
  have d:Differentiable ℝ (iteratedDeriv n charge4) := charge4_smooth.differentiable_iteratedDeriv n (by simp)
  unfold ladder; rw [iteratedDeriv_succ]; exact (d x).hasDerivAt

theorem discriminant_derivative (x : ℝ) : HasDerivAt discriminant (6*x) x := by
  apply ((((hasDerivAt_id' x).fun_pow 2).const_mul 3).const_add (scale^2)).congr_deriv
  simp; ring

theorem transported_zero (F : ℝ → ℝ) {x d : ℝ} (h : HasDerivAt F d x) (z : ∀s,F s=0) : d=0 := by
  have E:F=fun _=>0 := funext z
  rw [E] at h
  exact h.unique (hasDerivAt_const x 0)

theorem first_ladder_ode (x : ℝ) :
    discriminant x*ladder 1 x+15*x*ladder 0 x=0 := by
  rw [show ladder 1 x=charge5 x by simpa [ladder,iteratedDeriv_succ] using (charge_fifth x).deriv,
    show ladder 0 x=charge4 x by simp [ladder]]
  have q:discriminant x=disc x^2 := (square_disc x).symm
  rw [q]; unfold charge4 charge5; field_simp [(disc_pos x).ne']; ring

theorem ladder_recurrence (n : ℕ) (x : ℝ) :
    discriminant x*ladder (n+2) x+(6*(n:ℝ)+21)*x*ladder (n+1) x+
      3*((n:ℝ)+1)*((n:ℝ)+5)*ladder n x=0 := by
  induction n generalizing x with
  | zero =>
    have h:=((discriminant_derivative x).fun_mul (ladder_derivative 1 x)).add
      (((hasDerivAt_id' x).const_mul 15).fun_mul (ladder_derivative 0 x))
    have z:=transported_zero _ h first_ladder_ode
    simp only [Nat.cast_zero,zero_add,mul_zero,mul_one] at z ⊢
    linear_combination (norm:=ring) z
  | succ n ih =>
    let A:ℝ:=6*(n:ℝ)+21; let B:ℝ:=3*((n:ℝ)+1)*((n:ℝ)+5)
    have h:=(((discriminant_derivative x).fun_mul (ladder_derivative (n+2) x)).add
      (((hasDerivAt_id' x).const_mul A).fun_mul (ladder_derivative (n+1) x))).add
      ((ladder_derivative n x).const_mul B)
    have z:=transported_zero _ h ih
    dsimp only [A,B] at z; push_cast
    change discriminant x*ladder (n+2+1) x+(6*((n:ℝ)+1)+21)*x*ladder (n+2) x+
      3*((n:ℝ)+1+1)*((n:ℝ)+1+5)*ladder (n+1) x=0
    linear_combination (norm:=ring) z

theorem neutral_recursion (n : ℕ) :
    ladder (n+2) 0= -(3*((n:ℝ)+1)*((n:ℝ)+5)/scale^2)*ladder n 0 := by
  have e:=ladder_recurrence n 0
  simp only [discriminant,zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_mul] at e
  field_simp [scale_pos.ne']; linear_combination (norm:=ring) e

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
