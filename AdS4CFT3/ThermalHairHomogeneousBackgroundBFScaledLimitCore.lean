import Mathlib

/-! # Exact leading BF normal coefficient limits from genuine metric asymptotics

This small analytic core only uses ordinary positive-radius
geometry limits. The physical coupling and angular data enter as
the actual redshift ell combination and the scalar gradient.
The exact formulas retain the hyperbolic curvature coefficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open scoped Topology

theorem BF_background_drift_scaled {γ lam:ℝ} {d s Z p:ℝ→ℝ}
    (D:Tendsto d atTop (𝓝 1))
    (S:Tendsto (fun r=>s r/r^2) atTop (𝓝 1))
    (E:Tendsto (fun r=>r*Z r-2*s r+lam*d r) atTop (𝓝 (lam+2)))
    (Q:Tendsto (fun r=>r^2*p r) atTop (𝓝 0))
    (sn:∀ᶠ r in atTop,s r≠0):
    Tendsto (fun r=>r^2*(-(r*Z r-2*s r)/s r+γ*r^2*(p r)^2)) atTop (𝓝 (-2)):=by
  have L:=E.sub (D.const_mul lam)
  rw [show lam+2-lam*1=2 by ring] at L
  have H:=(L.div S one_ne_zero).neg.add ((Q.pow 2).const_mul γ)
  simp only [div_one,zero_pow (by norm_num:2≠0),mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),sn] with r rp sp
  simp only [Pi.div_apply]
  field_simp [rp.ne',sp]
  ring

theorem BF_background_mass_scaled {h:ℝ} {d s φ:ℝ→ℝ}
    (D1:Tendsto d atTop (𝓝 1))
    (D2:Tendsto (fun r=>r^2*(d r-1)) atTop (𝓝 0))
    (S1:Tendsto (fun r=>s r/r^2) atTop (𝓝 1))
    (S2:Tendsto (fun r=>r^2*(s r/r^2-1)) atTop (𝓝 (-1)))
    (V:Tendsto (fun r=>r*φ r) atTop (𝓝 0))
    (sn:∀ᶠ r in atTop,s r≠0):
    Tendsto (fun r=>r^2*((9/4)*(1-d r*r^2/s r)+h*(d r*r^2/s r)*(φ r)^2)) atTop (𝓝 (-(9/4:ℝ))):=by
  have X:=((S2.sub D2).div S1 one_ne_zero).const_mul (9/4:ℝ)
  have Y:=(((D1.div S1 one_ne_zero).mul (V.pow 2)).const_mul h)
  have L:=X.add Y
  rw [show (9/4:ℝ)*((-1-0)/1)+h*(1/1*0^2)= -(9/4:ℝ) by norm_num] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),sn] with r rp sp
  simp only [Pi.div_apply]
  field_simp [rp.ne',sp]
  ring

#print axioms BF_background_drift_scaled
#print axioms BF_background_mass_scaled
end AdS4CFT3.Scalar.Thermal.Homogeneous
