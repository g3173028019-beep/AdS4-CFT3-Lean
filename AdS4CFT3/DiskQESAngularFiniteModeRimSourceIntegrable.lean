import AdS4CFT3.DiskQESAngularFiniteModeRimHardySharp

/-!
# Actual integrability of the mode height term in the Jacobi rim current

The strong finite-energy rim bound gives |v(t)|² ≤ C t³.
Since w=1/[t²(1−t²)], this gives w|v| ≤ C' t⁻¹/²
on the true physical near-rim interval. This exponent
is genuinely integrable. It enables a finite strong
radial current trace for sourced QES modes instead of
assuming the normalizable t³ boundary expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_angular_weight_rim_sharp {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (T1 : t≤1/2):
    angularWeight t≤(4/3)/t^2 := by
  have X:t^2≤(1/2:ℝ)^2:=(sq_le_sq₀ T.1.le (by norm_num)).mpr T1
  have G:(3/4:ℝ)≤ang t:=by unfold ang;linarith only [X]
  have P:0<t^2:=sq_pos_of_pos T.1
  have W:0<ang t:=ang_pos T
  unfold angularWeight
  apply (div_le_div_iff₀ (mul_pos P W) P).mpr
  nlinarith only [mul_le_mul_of_nonneg_right G P.le]

theorem actual_rim_height_weighted_integrable {u : ℝ→ℝ} (U : radialC2 u)
    (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (I : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume):
    IntegrableOn (fun t=>angularWeight t*u t) (Ioo (0:ℝ) (1/2)) volume := by
  let E:=∫t in Ioo (0:ℝ) 1,radialWeight t*(deriv u t)^2
  let C:=sqrt (E*(4/9))
  have EN:0≤E:=setIntegral_nonneg measurableSet_Ioo fun t T=>
    mul_nonneg (div_pos (ang_pos T) (sq_pos_of_pos T.1)).le (sq_nonneg _)
  have CN:0≤C:=sqrt_nonneg _
  have R:IntervalIntegrable (fun t:ℝ=>t^(-(1/2:ℝ))) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have B:IntegrableOn (fun t:ℝ=>(4/3)*C*t^(-(1/2:ℝ))) (Ioo (0:ℝ) (1/2)) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (R.const_mul _)
  have WC:ContinuousOn angularWeight (Ioo (0:ℝ) (1/2)):=by
    intro t T
    have T0:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
    unfold angularWeight ang
    exact (continuous_const.continuousAt.div
      ((continuous_id.pow 2).mul (continuous_const.sub (continuous_id.pow 2))).continuousAt
      (mul_ne_zero (pow_ne_zero _ T.1.ne') (ang_pos T0).ne')).continuousWithinAt
  have UC:ContinuousOn u (Ioo (0:ℝ) (1/2)):=fun t T=>
    (U t ⟨T.1,T.2.trans (by norm_num)⟩).1.continuousAt.continuousWithinAt
  apply B.mono' ((WC.mul UC).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
  have T0:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans (by norm_num)⟩
  have W:0<angularWeight t:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T0))
  have K:=finite_radial_mode_actual_sharp_rim_height U L I T.1 T.2.le
  have S:sqrt (E*(4/9)*t^3)=C*t*sqrt t:=by
    rw [sqrt_mul (mul_nonneg EN (by norm_num))]
    unfold C
    rw [pow_succ,sqrt_mul (sq_nonneg t),sqrt_sq T.1.le]
    ring
  have A:|u t|≤C*t*sqrt t:=by
    rw [←S,←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt K
  change ‖angularWeight t*u t‖≤(4/3)*C*t^(-(1/2:ℝ))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg W.le]
  calc
    _≤((4/3)/t^2)*(C*t*sqrt t):=mul_le_mul
      (physical_angular_weight_rim_sharp T0 T.2.le) A (abs_nonneg _) (by positivity)
    _=(4/3)*C*t^(-(1/2:ℝ)):=by
      rw [rpow_neg T.1.le,←sqrt_eq_rpow]
      field_simp [T.1.ne',(sqrt_pos.mpr T.1).ne']
      rw [sq_sqrt T.1.le];ring

#print axioms actual_rim_height_weighted_integrable
end AdS4CFT3.DiskQES.Angular
