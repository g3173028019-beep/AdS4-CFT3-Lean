import AdS4CFT3.AnnularRTFluxBarrier

/-!
# Differential of the annular radial Hamilton characteristic

For positive momentum margin, differentiating the radial support with
respect to its conserved charge gives minus the spatial branch slope.
The identity holds before putting the path on shell. A joint chain rule
also supplies the height derivative needed to isolate the endpoint
current in the first variation.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.AnnularRT

def interceptT (t q : ℝ) :=
  ((-t-2*q^2*t^3)/sqrt (margin t q)*(t^2*sqrt (ang t))-
    sqrt (margin t q)*(2*t*sqrt (ang t)-t^3/sqrt (ang t)))/(t^2*sqrt (ang t))^2

theorem intercept_chain {T Q : ℝ→ℝ} {x v w : ℝ} (t : HasDerivAt T v x) (q : HasDerivAt Q w x)
    (inside : T x∈Ioo (0:ℝ) 1) (M : 0<margin (T x) (Q x)) :
    HasDerivAt (fun s=>intercept (T s) (Q s)) (interceptT (T x) (Q x)*v-branchSlope (T x) (Q x)*w) x := by
  have A := ang_pos inside
  have D : HasDerivAt (fun s=>ang (T s)) (-2*T x*v) x := angular_velocity.comp x t
  have Y : HasDerivAt (fun s=>margin (T s) (Q s)) ((-2*T x-4*(Q x)^2*(T x)^3)*v-2*Q x*(T x)^4*w) x := by
    apply (D.fun_sub ((q.fun_pow 2).fun_mul (t.fun_pow 4))).congr_deriv; ring
  apply ((Y.sqrt M.ne').fun_div ((t.fun_pow 2).fun_mul (D.sqrt A.ne')) (mul_pos (sq_pos_of_pos inside.1) (sqrt_pos.mpr A)).ne').congr_deriv
  unfold interceptT branchSlope
  field_simp [(sqrt_pos.mpr A).ne',(sqrt_pos.mpr M).ne',inside.1.ne']
  ring

theorem negative_slope_dual {t q : ℝ} (I : t∈Ioo (0:ℝ) 1) (M : 0<margin t q) :
    HasDerivAt (intercept t) (-branchSlope t q) q := by
  simpa only [mul_zero,zero_sub,mul_one] using intercept_chain (hasDerivAt_const q t) (hasDerivAt_id' q) I M

def chargeRate (a : ℝ) := -(1/(a*sqrt (ang a)))-2*sqrt (ang a)/a^3

theorem waist_charge_d {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : HasDerivAt waistCharge (chargeRate a) a := by
  apply ((angular_velocity.sqrt (ang_pos A).ne').fun_div ((hasDerivAt_id' a).fun_pow 2) (pow_ne_zero _ A.1.ne')).congr_deriv
  unfold chargeRate; field_simp [A.1.ne',(sqrt_pos.mpr (ang_pos A)).ne'] <;> ring

theorem charge_falls {a : ℝ} (A : a∈Ioo (0:ℝ) 1) : chargeRate a<0 := by
  have p := sqrt_pos.mpr (ang_pos A)
  have e : 0<1/(a*sqrt (ang a)) := div_pos zero_lt_one (mul_pos A.1 p)
  have f : 0<2*sqrt (ang a)/a^3 := div_pos (mul_pos (by norm_num) p) (pow_pos A.1 3)
  unfold chargeRate; linarith

theorem charge_strictly_falls : StrictAntiOn waistCharge (Ioo (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun a A=>(waist_charge_d A).continuousAt.continuousWithinAt)
  intro a A; rw [isOpen_Ioo.interior_eq] at A
  rw [(waist_charge_d A).deriv]; exact charge_falls A

#print axioms negative_slope_dual
#print axioms charge_strictly_falls
end AdS4CFT3.AnnularRT
