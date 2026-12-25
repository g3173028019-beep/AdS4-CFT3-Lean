import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-!
# Rational primitives for polynomial tests of the 11D angular cut

The original polar coordinate has uniform measure on [0,1]. A list
of rational coefficients can therefore be integrated exactly against
any integer power of the unshifted coordinate. The bridge to the real
Lebesgue integral follows from ordinary monomial integration; the
finite arithmetic certificates do not approximate the measure by a
mesh of quadrature nodes.
-/
namespace AdS4CFT3.MellinMixedKKAngularMomentPrimitive
open MeasureTheory
open scoped Interval
abbrev Row := List ℚ
def eval : Row → ℝ → ℝ
  | [],_=>0
  | a::r,t=>(a:ℝ)+t*eval r t
def add : Row → Row → Row
  | [],s=>s
  | a::r,[]=>a::r
  | a::r,b::s=>(a+b)::add r s
def scale (a:ℚ) (r:Row) : Row := r.map (a*·)
def product : Row → Row → Row
  | [],_=>[]
  | a::r,s=>add (scale a s) (0::product r s)
def power (r:Row) : ℕ → Row
  | 0=>[1]
  | n+1=>product (power r n) r
def primitive : Row → ℕ → ℚ
  | [],_=>0
  | a::r,k=> a/((k:ℚ)+1)+primitive r (k+1)
theorem eval_add (r s:Row) (t:ℝ) : eval (add r s) t=eval r t+eval s t := by
  induction r generalizing s with
  | nil=>simp [add,eval]
  | cons a r ih=>cases s with
    | nil=>simp [add,eval]
    | cons b s=>simp [add,eval,ih];ring
theorem eval_scale (a:ℚ) (r:Row) (t:ℝ) : eval (scale a r) t=(a:ℝ)*eval r t := by
  induction r with
  | nil=>simp [scale,eval]
  | cons b r h=>simp only [scale,List.map_cons,eval,Rat.cast_mul] at *;rw [h];ring
theorem eval_product (r s:Row) (t:ℝ) : eval (product r s) t=eval r t*eval s t := by
  induction r with
  | nil=>simp [product,eval]
  | cons a r ih=>simp [product,eval_add,eval_scale,eval,ih];ring
theorem eval_power (r:Row) (k:ℕ) (t:ℝ) : eval (power r k) t=(eval r t)^k := by
  induction k with
  | zero=>simp [power,eval]
  | succ k h=>simp [power,eval_product,h,pow_succ]
theorem continuous (r:Row) : Continuous (eval r) := by
  induction r with
  | nil=>exact continuous_const
  | cons a r h=>exact continuous_const.add (continuous_id.mul h)

theorem integral (r:Row) (k:ℕ) :
    (∫t in (0:ℝ)..1, t^k*eval r t) = (primitive r k:ℝ) := by
  induction r generalizing k with
  | nil=>simp [eval,primitive]
  | cons a r h=>
    have E:(fun t:ℝ=>t^k*eval (a::r) t)=(fun t=>(a:ℝ)*t^k+t^(k+1)*eval r t):=by
      funext t;simp only [eval,pow_succ];ring
    have A:IntervalIntegrable (fun t:ℝ=>(a:ℝ)*t^k) volume 0 1 :=
      (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    have B:IntervalIntegrable (fun t:ℝ=>t^(k+1)*eval r t) volume 0 1 :=
      ((continuous_pow (k+1)).mul (continuous r)).intervalIntegrable _ _
    rw [E,intervalIntegral.integral_add A B,intervalIntegral.integral_const_mul,integral_pow,h (k+1)]
    simp [primitive,div_eq_mul_inv]
theorem zeroth (r:Row) : (∫t in (0:ℝ)..1, eval r t) = (primitive r 0:ℝ) := by
  simpa only [pow_zero,one_mul] using integral r 0
#print axioms integral
end AdS4CFT3.MellinMixedKKAngularMomentPrimitive
