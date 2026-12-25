import AdS4CFT3.HoloDomainWall
/-! Einstein-scalar holographic F theorem in four bulk dimensions.
The geometric null curvature and scalar stress imply A''≤0.
F=π/(2G A'²) interpolates the round-sphere free energy at AdS vacua.
Radial coordinate increases towards the UV; this is a classical
two-derivative theorem with explicit Einstein equation/NEC input. -/
noncomputable section
namespace AdS4CFT3.DomainWall
open Real Set Filter
open scoped Topology

def Ffunction (G a:ℝ):ℝ:=π/(2*G*a^2)
theorem null_energy_concavity {w a b:ℝ}(hw:w≠0)
    (nec:0≤mixedRic (grid w a b) 0-mixedRic (grid w a b) 1):b≤0:=by
  rw [null_curvature w a b hw] at nec;linarith

theorem scalar_constraint {w a b G v:ℝ}(hw:w≠0)
    (eq:mixedRic (grid w a b) 0-mixedRic (grid w a b) 1=8*π*G*v^2):
    b= -4*π*G*v^2:=by
  rw [null_curvature w a b hw] at eq;linarith

theorem F_deriv {G:ℝ}(hG:0<G){a:ℝ→ℝ}{r b:ℝ}(ha:0<a r)(hd:HasDerivAt a b r):
    HasDerivAt (fun x=>Ffunction G (a x)) (-π*b/(G*(a r)^3)) r:=by
  unfold Ffunction
  convert (hasDerivAt_const r (π:ℝ)).fun_div ((hd.pow 2).const_mul (2*G)) (by simpa only [Pi.pow_apply] using (show 2*G*(a r)^2≠0 by positivity)) using 1
  simp only [Pi.pow_apply];field_simp [hG.ne',ha.ne'] <;>ring

theorem F_monotone {G:ℝ}(hG:0<G){a b:ℝ→ℝ}{s t:ℝ}
    (ha:∀r∈Icc s t,0<a r)
    (hd:∀r∈Icc s t,HasDerivAt a (b r) r)
    (nec:∀r∈Ioo s t,b r≤0):
    MonotoneOn (fun r=>Ffunction G (a r)) (Icc s t):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro r hr;exact (F_deriv hG (ha r hr) (hd r hr)).continuousAt.continuousWithinAt
  · intro r hr
    have h:=interior_subset hr
    exact (F_deriv hG (ha r h) (hd r h)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    have hp:=ha r (Ioo_subset_Icc_self hr)
    rw [(F_deriv hG hp (hd r (Ioo_subset_Icc_self hr))).deriv]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pi_pos.le) (nec r hr)) (by positivity)

theorem fixed_point (G L:ℝ):
    Ffunction G (1/L)=π*L^2/(2*G):=by
  unfold Ffunction
  by_cases h:L=0
  · simp [h]
  · field_simp [h] <;>ring

#print axioms scalar_constraint
#print axioms F_monotone
#print axioms fixed_point
end AdS4CFT3.DomainWall
