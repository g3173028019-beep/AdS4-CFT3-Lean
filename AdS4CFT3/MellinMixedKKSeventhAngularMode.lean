import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
/-!
# A smooth invisible partial wave of the eleven-dimensional angular cut

Let t be the uniform bulk polar parameter on [0,1], and let the
observed angular coordinate be u=(1+t²)/2. Its first seven power
moments only see even polynomials through degree twelve in t. The
degree-fourteen ordinary Legendre mode is therefore the first smooth
even partial wave they can miss. Here its amplitude bound is proved
from its endpoint energy, not imposed as a positivity assumption.
-/
namespace AdS4CFT3.MellinMixedKKSeventhAngularMode
open Polynomial Set
noncomputable section

def leg : ℝ[X] :=
  C (1/2048:ℝ) * (5014575*X^14-16900975*X^12+22309287*X^10-14549535*X^8+
    4849845*X^6-765765*X^4+45045*X^2-429)
def mode (t:ℝ) : ℝ := leg.eval t
def energy : ℝ[X] := (1-X^2)*leg.derivative^2+210*leg^2

theorem legendre_equation :
    (1-X^2)*leg.derivative.derivative - 2*X*leg.derivative + 210*leg = 0 := by
  norm_num [leg,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.C_ofNat]
  ring

theorem energy_equation : energy.derivative = 2*X*leg.derivative^2 := by
  simp only [energy,Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_one,Polynomial.derivative_X,Polynomial.derivative_pow,Polynomial.derivative_ofNat,Polynomial.C_ofNat,
    one_mul,mul_one,zero_mul,zero_add,sub_zero,neg_mul,Nat.cast_ofNat]
  linear_combination 2*leg.derivative*legendre_equation

theorem endpoint : mode 1 = 1 := by norm_num [mode,leg]
theorem energy_one : energy.eval 1 = 210 := by
  have H:leg.eval 1=1:=endpoint
  simp [energy,H]
theorem energy_increases : MonotoneOn energy.eval (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) energy.continuous.continuousOn
  · intro x hx
    exact (energy.hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(energy.hasDerivAt x).deriv,energy_equation]
    simp only [eval_mul,eval_pow,eval_X,eval_ofNat]
    positivity [hx.1]
theorem bounded {t:ℝ} (lo:0≤t) (hi:t≤1) : |mode t| ≤ 1 := by
  have E:=energy_increases (show t∈Icc (0:ℝ) 1 from ⟨lo,hi⟩)
    (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num) hi
  change energy.eval t ≤ energy.eval 1 at E
  rw [energy_one] at E
  simp only [energy,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_pow,eval_ofNat] at E
  change |leg.eval t|≤1
  have f:0≤1-t^2:=by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  have e:=mul_nonneg f (sq_nonneg (leg.derivative.eval t))
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (leg.eval t+1)],by nlinarith [sq_nonneg (leg.eval t-1)]⟩

def density (s t:ℝ) : ℝ := 1+s*mode t
theorem density_nonneg {s t:ℝ} (amp:|s|≤1) (lo:0≤t) (hi:t≤1) : 0≤density s t := by
  have H:|s*mode t|≤1:=by simpa only [abs_mul,one_mul] using
    (mul_le_mul amp (bounded lo hi) (abs_nonneg _) zero_le_one)
  have A : -(1:ℝ) ≤ s*mode t :=(abs_le.mp H).1
  unfold density;linarith
theorem uniformly_positive {s t:ℝ} (amp:|s|<1) (lo:0≤t) (hi:t≤1) :
    0 < 1-|s| ∧ 1-|s| ≤ density s t := by
  refine ⟨sub_pos.mpr amp,?_⟩
  have H:|s*mode t|≤|s|:=by
    rw [abs_mul];simpa only [mul_one] using (mul_le_mul_of_nonneg_left (bounded lo hi) (abs_nonneg s))
  have A : -|s|≤s*mode t :=(abs_le.mp H).1
  unfold density;linarith
theorem density_continuous (s:ℝ) : Continuous (density s) := by
  unfold density mode
  exact continuous_const.add (continuous_const.mul leg.continuous)
#print axioms bounded
end
end AdS4CFT3.MellinMixedKKSeventhAngularMode
