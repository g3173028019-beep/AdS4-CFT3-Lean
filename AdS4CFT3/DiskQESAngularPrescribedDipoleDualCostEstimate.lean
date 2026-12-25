import AdS4CFT3.DiskQESAngularPrescribedDipoleDualLowerBound

/-!
# Explicit numerical-normalization bound for the prescribed dipole state
For the independent dipole state at subcritical amplitude
β=εα, the angular dual current cost is bounded by its
actual weighted L² integral. Since b²≤1, integrating
t²(1−t²) sin² φ over the physical disk yields 2π/15.
Thus the true generalized entropy is bounded below
by −(2π/15) εα². This is an analytic uniform lower
bound, not a numerical quadrature or an existence claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem actual_dipole_angular_envelope_integral :
    (∫x:ℝ×ℝ,x.1^2*ang x.1*(sin x.2)^2 ∂diskMeasure)=2*π/15 := by
  have R:IntervalIntegrable (fun t:ℝ=>t^2*ang t) volume 0 1:=
    (by unfold ang;fun_prop : Continuous (fun t:ℝ=>t^2*ang t)).continuousOn.intervalIntegrable
  have A:IntervalIntegrable (fun φ:ℝ=>(sin φ)^2) volume 0 (2*π):=(continuous_sin.pow 2).continuousOn.intervalIntegrable
  have R0:Integrable (fun t:ℝ=>t^2*ang t) RadialChartMeasure:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp R
  have A0:Integrable (fun φ:ℝ=>(sin φ)^2) fullCircleVolume:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤2*π)).mp A
  have RA:Integrable (fun x:ℝ×ℝ=>x.1^2*ang x.1*(sin x.2)^2) (RadialChartMeasure.prod fullCircleVolume):= R0.mul_prod A0
  change (∫x:ℝ×ℝ,x.1^2*ang x.1*(sin x.2)^2 ∂RadialChartMeasure.prod fullCircleVolume)=_
  rw [integral_prod _ RA]
  have C:(∫φ:ℝ,(sin φ)^2 ∂fullCircleVolume)=π:=by
    change (∫φ in Ioc (0:ℝ) (2*π),(sin φ)^2)=π
    rw [←intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π),integral_sin_sq]
    rw [sin_zero,sin_two_pi,zero_mul,zero_mul,sub_self,zero_add,sub_zero]
    ring
  have D:(∫t:ℝ,t^2*ang t ∂RadialChartMeasure)=2/15:=by
    change (∫t in Ioo (0:ℝ) 1,t^2*ang t)=_
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
    have E:(fun t:ℝ=>t^2*ang t)=fun t=>t^2-t^4:=by funext t;unfold ang;ring
    have I2:IntervalIntegrable (fun t:ℝ=>t^2) volume 0 1:=(continuous_id.pow 2).continuousOn.intervalIntegrable
    have I4:IntervalIntegrable (fun t:ℝ=>t^4) volume 0 1:=(continuous_id.pow 4).continuousOn.intervalIntegrable
    rw [E,intervalIntegral.integral_sub I2 I4,integral_pow,integral_pow]
    norm_num
  have E:(fun t:ℝ=>∫φ:ℝ,t^2*ang t*(sin φ)^2 ∂fullCircleVolume)=fun t=>t^2*ang t*π:=by
    funext t
    rw [integral_const_mul,C]
  rw [E,integral_mul_const,D]
  ring

theorem actual_dipole_physical_dual_cost_bound {β : ℝ} (B : β^2≤27/4):
    actualWeakAreaDualCost (compactPhysicalDualCurrent (actual_compact_dipole_dual_current_data β))≤(2*π/15)*β^2 := by
  let S:=actual_compact_dipole_dual_current_data β
  let j:=compactPhysicalDualCurrent S
  have J:=actual_compact_physical_dual_current_admissible S (actual_dipole_current_sharp_saturation B)
  have I:=actual_weak_area_dual_density_integrable j J
  have R:IntervalIntegrable (fun t:ℝ=>t^2*ang t) volume 0 1:=
    (by unfold ang;fun_prop : Continuous (fun t:ℝ=>t^2*ang t)).continuousOn.intervalIntegrable
  have A:IntervalIntegrable (fun φ:ℝ=>(sin φ)^2) volume 0 (2*π):=(continuous_sin.pow 2).continuousOn.intervalIntegrable
  have R0:Integrable (fun t:ℝ=>t^2*ang t) RadialChartMeasure:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp R
  have A0:Integrable (fun φ:ℝ=>(sin φ)^2) fullCircleVolume:=(intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤2*π)).mp A
  have RA:Integrable (fun x:ℝ×ℝ=>x.1^2*ang x.1*(sin x.2)^2) diskMeasure:=R0.mul_prod A0
  have E:(2*π/15)*β^2=∫x:ℝ×ℝ,β^2*(x.1^2*ang x.1*(sin x.2)^2) ∂diskMeasure:=by
    rw [integral_const_mul,actual_dipole_angular_envelope_integral,mul_comm]
  rw [E]
  unfold actualWeakAreaDualCost
  apply integral_mono_ae I (RA.const_mul _)
  obtain ⟨U,V⟩:=actual_compact_physical_dual_current_reps S
  filter_upwards [U,V,J,ae_actual_depth] with x G H T X
  apply (actual_area_fenchel_dual_bound X.1 T).trans
  change (j 0 x)^2+(j 1 x)^2≤_
  rw [G,H,div_pow,div_pow,sq_sqrt (show 0≤radialWeight x.1 from
    (div_pos (ang_pos X) (sq_pos_of_pos X.1)).le),
    sq_sqrt (show 0≤angularWeight x.1 from (one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le)]
  unfold compactDipoleDualRadialCurrent compactDipoleDualAngularCurrent angularWeight
  simp only [zero_pow (by norm_num : (2:ℕ)≠0),zero_div,zero_add,div_div_eq_mul_div,div_one]
  have B0:(compactDipoleBump x.1)^2≤1:=by
    have T:=pow_le_pow_left₀ (show 0≤compactDipoleBump x.1 from compactDipoleBump.nonneg) (show compactDipoleBump x.1≤1 from compactDipoleBump.le_one) 2
    simpa only [one_pow] using T
  nlinarith only [mul_le_mul_of_nonneg_left B0
    (show 0≤β^2*(sin x.2)^2*x.1^2*ang x.1 from mul_nonneg (by positivity) (ang_pos X).le)]

theorem actual_prescribed_dipole_affine_entropy_explicit_lower_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps α : ℝ} (E : 0<eps)
    (B : (eps*α)^2≤27/4) (v : periodicPhysicalClosure H P):
    -(2*π/15)*eps*α^2≤actualExactWeakGeneralizedEntropy H P
      (actualAffineStateEntropy (diskPhysicalHeightL2 (compactDipolePhysicalGraph α))) v eps := by
  have L:=actual_prescribed_dipole_affine_entropy_bounded_below H P E B v
  have C:=actual_dipole_physical_dual_cost_bound B
  apply le_trans ?_ L
  apply (le_div_iff₀ E).mpr
  nlinarith only [C]

#print axioms actual_prescribed_dipole_affine_entropy_explicit_lower_bound
end AdS4CFT3.DiskQES.Angular
