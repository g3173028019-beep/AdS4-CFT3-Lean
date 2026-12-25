import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore

/-!
# Strong near-rim physical Hardy control for a classical finite-energy mode
For t≤1/2, the inverse radial Jacobi coefficient
t²/(1−t²) is bounded by (4/3)t². The exact compact
weighted Cauchy estimate consequently gives a much
stronger local |u(t)−u(r)|² bound proportional to t³.
If the true rim trace is zero, this is sufficient to
make w u locally integrable at the conformal boundary and
bootstrap the actual sourced radial Jacobi flux.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem physical_inverse_radial_weight_rim_sharp {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (H : t≤1/2):
    (radialWeight t)⁻¹≤(4/3)*t^2 := by
  unfold radialWeight
  rw [inv_div]
  apply (div_le_iff₀ (ang_pos T)).mpr
  have G:0≤1/4-t^2:=by
    have Q: t^2≤(1/2:ℝ)^2:=(sq_le_sq₀ T.1.le (by norm_num)).mpr H
    norm_num at Q
    linarith only [Q]
  have M:=mul_nonneg (sq_nonneg t) G
  unfold ang
  nlinarith only [M]

theorem actual_compact_radial_energy_rim_sharp {u : ℝ→ℝ} (U : radialC2 u)
    {r t : ℝ} (R : 0<r) (RT : r<t) (T : t≤1/2)
    (I : IntegrableOn (fun x=>radialWeight x*(deriv u x)^2) (Ioo (0:ℝ) 1) volume):
    (u t-u r)^2≤(∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv u x)^2)*(4/9)*t^3 := by
  let f:=fun x=>sqrt (radialWeight x)*deriv u x
  let g:=fun x=>(sqrt (radialWeight x))⁻¹
  let μ:=volume.restrict (Ioc r t)
  have Z:∀x∈Icc r t,x∈Ioo (0:ℝ) 1:=fun x X=>⟨R.trans_le X.1,X.2.trans_lt (T.trans_lt (by norm_num))⟩
  have P:∀x∈Icc r t,0<radialWeight x:=fun x X=>div_pos (ang_pos (Z x X)) (sq_pos_of_pos (Z x X).1)
  have PC:ContinuousOn radialWeight (Icc r t):=by
    intro x X
    unfold radialWeight ang
    exact ((continuous_const.sub (continuous_id.pow 2)).continuousAt.div
      ((continuous_id.pow 2).continuousAt) (pow_ne_zero _ (Z x X).1.ne')).continuousWithinAt
  have D:ContinuousOn (deriv u) (Icc r t):=fun x X=>(U x (Z x X)).2.continuousAt.continuousWithinAt
  have FC:ContinuousOn f (Icc r t):=PC.sqrt.mul D
  have GC:ContinuousOn g (Icc r t):=PC.sqrt.inv₀ (fun x X=>(sqrt_pos.mpr (P x X)).ne')
  have FI:Integrable f μ:=(FC.intervalIntegrable_of_Icc RT.le).1
  have GI:Integrable g μ:=(GC.intervalIntegrable_of_Icc RT.le).1
  have F2:Integrable (fun x=>f x^2) μ:=((FC.pow 2).intervalIntegrable_of_Icc RT.le).1
  have G2:Integrable (fun x=>g x^2) μ:=((GC.pow 2).intervalIntegrable_of_Icc RT.le).1
  have X:=integral_real_cauchy_sq ((memLp_two_iff_integrable_sq FI.aestronglyMeasurable).mpr F2)
    ((memLp_two_iff_integrable_sq GI.aestronglyMeasurable).mpr G2)
  have E:(∫x,f x*g x ∂μ)=u t-u r := by
    unfold μ
    rw [←intervalIntegral.integral_of_le RT.le]
    have J:(∫x in r..t,f x*g x)=∫x in r..t,deriv u x:=by
      apply intervalIntegral.integral_congr
      intro x X
      rw [uIcc_of_le RT.le] at X
      unfold f g
      field_simp [(sqrt_pos.mpr (P x X)).ne']
    rw [J]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x X
      rw [uIcc_of_le RT.le] at X
      exact (U x (Z x X)).1.hasDerivAt
    · exact D.intervalIntegrable_of_Icc RT.le
  have F3:(∫x,f x^2 ∂μ)≤∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv u x)^2:=by
    have J:(∫x,f x^2 ∂μ)=∫x in Ioc r t,radialWeight x*(deriv u x)^2:=by
      unfold μ
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x X
      change (sqrt (radialWeight x)*deriv u x)^2=radialWeight x*(deriv u x)^2
      rw [mul_pow,sq_sqrt (P x (Ioc_subset_Icc_self X)).le]
    rw [J]
    apply setIntegral_mono_set I
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
      exact mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
    · exact ae_of_all _ fun x X=>Z x (Ioc_subset_Icc_self X)
  have G3:(∫x,g x^2 ∂μ)≤(4/9)*t^3:=by
    have J:(∫x,g x^2 ∂μ)=∫x in r..t,(radialWeight x)⁻¹:=by
      unfold μ
      rw [intervalIntegral.integral_of_le RT.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x X
      change (sqrt (radialWeight x))⁻¹^2=(radialWeight x)⁻¹
      rw [inv_pow,sq_sqrt (P x (Ioc_subset_Icc_self X)).le]
    rw [J]
    have CI:IntervalIntegrable (fun x=>(radialWeight x)⁻¹) volume r t:=
      (PC.inv₀ (fun x X=>(P x X).ne')).intervalIntegrable_of_Icc RT.le
    have L:(∫x in r..t,(radialWeight x)⁻¹)≤∫x in r..t,(4/3)*x^2:=by
      apply intervalIntegral.integral_mono_on RT.le CI ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
      intro x X
      exact physical_inverse_radial_weight_rim_sharp (Z x X) (X.2.trans T)
    rw [intervalIntegral.integral_const_mul,integral_pow] at L
    nlinarith only [L,pow_nonneg R.le 3]
  have N:0≤∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv u x)^2:=
    setIntegral_nonneg measurableSet_Ioo fun x X=>mul_nonneg (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le (sq_nonneg _)
  rw [E] at X
  exact X.trans ((mul_le_mul F3 G3 (integral_nonneg fun _=>sq_nonneg _) N).trans_eq (by ring))

theorem finite_radial_mode_actual_sharp_rim_height {u : ℝ→ℝ} (U : radialC2 u)
    (L : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0))
    (I : IntegrableOn (fun x=>radialWeight x*(deriv u x)^2) (Ioo (0:ℝ) 1) volume)
    {t : ℝ} (T : 0<t) (T1 : t≤1/2):
    (u t)^2≤(∫x in Ioo (0:ℝ) 1,radialWeight x*(deriv u x)^2)*(4/9)*t^3 := by
  have A:Tendsto (fun r=>(u t-u r)^2) (𝓝[>] (0:ℝ)) (𝓝 ((u t)^2)):=by
    simpa only [sub_zero] using (tendsto_const_nhds.sub L).pow 2
  apply le_of_tendsto A
  filter_upwards [Ioo_mem_nhdsGT T] with r R
  exact actual_compact_radial_energy_rim_sharp U R.1 R.2 T1 I

#print axioms finite_radial_mode_actual_sharp_rim_height
end AdS4CFT3.DiskQES.Angular
