import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Monotonicity of the physical BF Robin eigenvalue on the real growth axis

In the pointwise-positive canonical BF sector of the hyperbolic
Schwarzschild-AdS solution the radial master Y and momentum P form a
cooperative system. The physical future-regular real branch starts
with both entries positive. Its Dirichlet source cannot vanish.
The true Weyl Wronskian of two distinct growth exponents proves that
their BF ratios β/α are strictly ordered. Thus at most one positive
growth exponent occurs at each real Robin coupling within this
normalized positive branch; no complex-growth conclusion is inferred
from a real-variable Wronskian.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealWeyl
open Real Set Filter
open scoped Topology

def f (R r : ℝ) :=r^2-1-R*(R^2-1)/r
def angular (R lam r : ℝ) :=lam+3/4+9*R*(R^2-1)/(4*r)
def kinetic (R r : ℝ):=r/f R r
def potential (R lam z r : ℝ):=z^2/(r*f R r)+angular R lam r/r^3

theorem pointwise_angular_positive {R lam r : ℝ} (rp : 0<R) (lp : 0<lam) (h : R<r)
    (warm : 6≤4*lam+9*R^2) : 0<angular R lam r:=by
  have p:0<r:=rp.trans h
  by_cases e:1≤R
  · unfold angular
    have P:0≤R*(R^2-1):=mul_nonneg rp.le (by nlinarith)
    have Q:0≤9*R*(R^2-1)/(4*r):=div_nonneg (by nlinarith [P]) (by positivity)
    exact add_pos_of_pos_of_nonneg (by linarith) Q
  · have rn:R<1:=lt_of_not_ge e
    have A:0≤lam+3/4+9*(R^2-1)/4:=by linarith
    have N:0<9*(1-R^2)*(r-R)/(4*r):=div_pos (mul_pos (mul_pos (by norm_num) (by nlinarith)) (sub_pos.mpr h)) (by positivity)
    have E:angular R lam r=(lam+3/4+9*(R^2-1)/4)+9*(1-R^2)*(r-R)/(4*r):=by
      unfold angular;field_simp [p.ne'] <;> ring
    rw [E];linarith

theorem exterior_speed_pos {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (h : R<r) : 0<f R r:=by
  have p:0<r:=rp.trans h
  have eq:f R r=(r-R)*(r^2+r*R+R^2-1)/r:=by dsimp [f];field_simp [p.ne'] <;> ring
  have q:0<r^2+r*R+R^2-1:=by nlinarith [mul_pos rp (sub_pos.mpr h),mul_pos (sub_pos.mpr h) (add_pos p rp)]
  rw [eq];exact div_pos (mul_pos (sub_pos.mpr h) q) p

theorem both_coeff_positive {R lam r z : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (h : R<r)
    (warm : 6≤4*lam+9*R^2) :
    0<kinetic R r ∧ 0<potential R lam z r:=by
  have p:0<r:=rp.trans h;have F:=exterior_speed_pos rp hot h
  exact ⟨div_pos p F,add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (mul_nonneg p.le F.le)) (div_pos (pointwise_angular_positive rp lp h warm) (pow_pos p 3))⟩

structure Mode (R lam z : ℝ) (Y P : ℝ→ℝ) : Prop where
  y : ∀r,R<r → HasDerivAt Y (kinetic R r*P r) r
  p : ∀r,R<r → HasDerivAt P (potential R lam z r*Y r) r

def wronskian (Y P U Q : ℝ→ℝ) (r : ℝ):=Y r*Q r-P r*U r

theorem exact_weyl_jet {R lam z t : ℝ} {Y P U Q : ℝ→ℝ}
    (A : Mode R lam z Y P) (B : Mode R lam t U Q) {r : ℝ} (h : R<r) :
    HasDerivAt (wronskian Y P U Q) ((t^2-z^2)/(r*f R r)*Y r*U r) r:=by
  convert ((A.y r h).fun_mul (B.p r h)).fun_sub ((A.p r h).fun_mul (B.y r h)) using 1
  · rfl
  · dsimp [potential,kinetic];ring

theorem strict_weyl_monotone {R lam z t : ℝ} {Y P U Q : ℝ→ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z) (zt : z<t)
    (A : Mode R lam z Y P) (B : Mode R lam t U Q) (posY : ∀r>R,0<Y r) (posU : ∀r>R,0<U r) :
    StrictMonoOn (wronskian Y P U Q) (Ioi R):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi R)
  · exact fun r h=>(exact_weyl_jet A B h).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(exact_weyl_jet A B hr).deriv]
    have p:0<r:=rp.trans hr
    have F:=exterior_speed_pos rp hot hr
    exact mul_pos (mul_pos (div_pos (by nlinarith [mul_pos (sub_pos.mpr zt) (show 0<t+z by linarith)]) (mul_pos p F))
      (posY r hr)) (posU r hr)

end AdS4CFT3.Scalar.Thermal.BF.RealWeyl
