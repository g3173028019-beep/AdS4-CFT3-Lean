import AdS4CFT3.StripThermalGapLimit
/-! First variation of the actual hemispherical surface in a thermal
AdS4 perturbation, following the ball first-law setting of
Blanco–Casini–Hung–Myers (arXiv:1305.3182). A boundary energy
comparison is separate from the fixed-surface area calculation. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set MeasureTheory Filter
open scoped Topology

-- Dimensionless m = physical mass parameter times R³.
def f (m t:ℝ):ℝ:=1-m*t^3
def metric (m t:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![(1/f m t+t^2/(1-t^2))/t^2,0;0,(1-t^2)/t^2]
def density (m t:ℝ):ℝ:=sqrt (metric m t).det
def finiteDensity (m t:ℝ):ℝ:=(sqrt ((1-m*t^5)/(1-m*t^3))-1)/t^2
def variation (t:ℝ):ℝ:=t*(1-t^2)/2

theorem hemisphere_metric {m t:ℝ}(ht:t∈Ioo 0 1)(hm:|m|<1):
    density m t=sqrt ((1-m*t^5)/(1-m*t^3))/t^2:=by
  have a:0<1-t^2:=sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have fm:0<1-m*t^3:=by
    have h:=mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self m) hm) (pow_pos ht.1 3)
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : 3≠0)]
  have f5:0<1-m*t^5:=by
    have h:=mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_abs_self m) hm) (pow_pos ht.1 5)
    nlinarith [pow_lt_one₀ ht.1.le ht.2 (by norm_num : 5≠0)]
  unfold density metric f
  rw [Matrix.det_fin_two]
  change sqrt ((1/(1-m*t^3)+t^2/(1-t^2))/t^2*((1-t^2)/t^2)-0*0)=_
  simp only [mul_zero,sub_zero]
  rw [show (1/(1-m*t^3)+t^2/(1-t^2))/t^2*((1-t^2)/t^2)=
      ((1-m*t^5)/(1-m*t^3))/(t^2)^2 by field_simp [fm.ne',a.ne',ht.1.ne'];ring]
  rw [Real.sqrt_div (by positivity),sqrt_sq (sq_nonneg _)]

theorem density_derivative {t:ℝ}(ht:t∈Ioo 0 1):
    HasDerivAt (fun m=>finiteDensity m t) (variation t) 0:=by
  have h:=((hasDerivAt_id' (0:ℝ)).mul_const (t^5)).const_sub 1
  have j:=((hasDerivAt_id' (0:ℝ)).mul_const (t^3)).const_sub 1
  have R:=h.fun_div j (by norm_num)
  have D:=((R.sqrt (by norm_num)).sub_const 1).div_const (t^2)
  convert D using 1
  · unfold finiteDensity;rfl
  · unfold variation;norm_num;field_simp [ht.1.ne'];ring

#print axioms hemisphere_metric
#print axioms density_derivative
end AdS4CFT3.DiskThermal
