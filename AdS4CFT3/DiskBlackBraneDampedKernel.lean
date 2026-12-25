import AdS4CFT3.DiskBlackBraneAxisFixedPoint

/-!
# Exponential control of the axis Volterra kernel

Monotonicity of w(s)=s(2−s) gives a variable-majorant estimate, not
just the local x·sup bound. After exponential damping the primitive
has norm ≤ 1/c on every interval of length at most one, uniformly in
the endpoint where the weight vanishes.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem integral_dist_majorant {f g H : ℝ→ℝ} (cf : Continuous f) (cg : Continuous g)
    (cH : Continuous H) {x : ℝ} (x0 : 0≤x) (h : ∀ s∈Icc 0 x, dist (f s) (g s)≤H s) :
    dist (∫s in (0:ℝ)..x,f s) (∫s in (0:ℝ)..x,g s)≤∫s in (0:ℝ)..x,H s := by
  rw [Real.dist_eq,←intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_integral_norm (f:=fun s=>f s-g s) x0).trans
  exact intervalIntegral.integral_mono_on x0 ((cf.sub cg).norm.intervalIntegrable _ _) (cH.intervalIntegrable _ _) h

theorem axis_dist_majorant {f g H : ℝ→ℝ} (cf : Continuous f) (cg : Continuous g)
    (cH : Continuous H) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (h : ∀ s∈Icc 0 x, dist (f s) (g s)≤H s) :
    dist (axisPrimitive f x) (axisPrimitive g x)≤∫s in (0:ℝ)..x,H s := by
  rcases eq_or_lt_of_le hx.1 with r|xp
  · subst x; simp
  have w := weight_pos ⟨xp,hx.2⟩
  have cw : Continuous axisWeight := by unfold axisWeight; fun_prop
  have E := integral_dist_majorant (cw.mul cf) (cw.mul cg) (cH.const_mul (axisWeight x)) xp.le (by
    intro s hs
    simp only [Pi.mul_apply]
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (weight_nonneg ⟨hs.1,hs.2.trans hx.2⟩)]
    exact mul_le_mul (weight_mono hs.2 hx.2) (h s hs) (abs_nonneg _) w.le)
  rw [intervalIntegral.integral_const_mul] at E
  unfold axisPrimitive
  rw [Real.dist_eq,←sub_div,abs_div,abs_of_pos w,div_le_iff₀ w]
  exact E.trans_eq (mul_comm _ _)

theorem exp_majorant_integral (B : ℝ) {c : ℝ} (c0 : 0<c) (x : ℝ) :
    (∫s in (0:ℝ)..x,B*exp (c*s))=B*(exp (c*x)-1)/c := by
  let P (s : ℝ) := B*exp (c*s)/c
  have D (s : ℝ) : HasDerivAt P (B*exp (c*s)) s := by
    apply (((((hasDerivAt_id' s).const_mul c).exp).const_mul B).div_const c).congr_deriv
    field_simp [c0.ne']
  have C : Continuous (fun s=>B*exp (c*s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>D s) (C.intervalIntegrable _ _)]
  unfold P; simp only [mul_zero,exp_zero,mul_one]; ring

theorem damped_exp_gain {B c x : ℝ} (B0 : 0≤B) (c0 : 0<c) :
    exp (-(c*x))*(∫s in (0:ℝ)..x,B*exp (c*s))≤B/c := by
  rw [exp_majorant_integral B c0,Real.exp_neg,←mul_div_assoc,div_le_div_iff_of_pos_right c0]
  have ep := exp_pos (c*x)
  rw [←div_eq_inv_mul,div_le_iff₀ ep]
  nlinarith

/-- Damp an entire path on the product max norm. -/
def rayScale (a : ℝ) (z : ℝ×ℝ) : ℝ×ℝ := (a*z.1,a*z.2)

theorem rayScale_dist {a : ℝ} (ha : 0≤a) (u v : ℝ×ℝ) :
    dist (rayScale a u) (rayScale a v)=a*dist u v := by
  change max |a*u.1-a*v.1| |a*u.2-a*v.2|=a*max |u.1-v.1| |u.2-v.2|
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_nonneg ha,mul_max_of_nonneg _ _ ha]

theorem rayScale_cancel (r : ℝ) (z : ℝ×ℝ) : rayScale (exp r) (rayScale (exp (-r)) z)=z := by
  rcases z with ⟨u,v⟩; unfold rayScale; dsimp; rw [exp_neg]; field_simp [(exp_pos r).ne']

#print axioms axis_dist_majorant
#print axioms damped_exp_gain
end AdS4CFT3.DiskThermal.BlackBrane
