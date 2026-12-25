import AdS4CFT3.DiskQESAngularRadialSmallAmplitudeEntropyLimit

/-!
# Exact constant-source small-amplitude physical entropy coefficient

For F=M the unit tail norm density is
 M² t²(1−t)/(1+t).
The rational integrand decomposes as
 −t²+2t−2+2/(1+t), whose integral is
 2 log 2−4/3.
Consequently the actual full physical generalized
entropy infimum divided by ε tends to
 −π M² (2 log 2−4/3), with the stated normalization.
This explicit coefficient cross-checks the exact
nonlinear radial entropy against its weak source limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem constant_radial_unit_norm_density_eq (M : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialUnitCurrentNormDensity (fun _=>M) t=M^2*(t^2*(1-t)/(1+t)) := by
  unfold radialUnitCurrentNormDensity
  rw [constant_radial_tail_current]
  unfold radialWeight ang
  have P:0<1-t^2:=ang_pos T
  have V:0<1+t:=by linarith only [T.1]
  field_simp [T.1.ne',P.ne',V.ne']
  ring

theorem constant_radial_unit_norm_integral (M : ℝ):
    (∫t in Ioo (0:ℝ) 1,radialUnitCurrentNormDensity (fun _=>M) t)=M^2*(2*log 2-4/3) := by
  have A:∀t∈Ioo (0:ℝ) 1,t^2*(1-t)/(1+t)= -t^2+2*t-2+2/(1+t):=by
    intro t T
    field_simp [(show 0<1+t by linarith only [T.1]).ne']
    ring
  have B:(∫t in Ioo (0:ℝ) 1,radialUnitCurrentNormDensity (fun _=>M) t)=
      M^2*(∫t in Ioo (0:ℝ) 1,-t^2+2*t-2+2/(1+t)):=by
    rw [←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t T
    rw [constant_radial_unit_norm_density_eq M T,A t T]
  rw [B,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have C:ContinuousOn (fun t:ℝ=>2/(1+t)) (Icc (0:ℝ) 1):=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn (fun x X=>(show 0<1+x by linarith only [X.1]).ne')
  have C0:IntervalIntegrable (fun t:ℝ=>2/(1+t)) volume 0 1:=C.intervalIntegrable_of_Icc zero_le_one
  have I:IntervalIntegrable (fun t:ℝ=>-t^2+2*t-2) volume 0 1:=(by fun_prop : Continuous (fun t:ℝ=>-t^2+2*t-2)).intervalIntegrable _ _
  have D:(∫t:ℝ in 0..1,2/(1+t))=2*log 2:=by
    have V:(fun t:ℝ=>2/(1+t))=fun t=>2*(1+t)⁻¹:=by funext t;rw [div_eq_mul_inv]
    rw [V,intervalIntegral.integral_const_mul]
    rw [show (fun t:ℝ=>(1+t)⁻¹)=fun t=>(t+1)⁻¹ by funext t;rw [add_comm],
      intervalIntegral.integral_comp_add_right]
    norm_num only [zero_add,one_add_one_eq_two]
    rw [integral_inv (by norm_num : (0:ℝ)∉uIcc 1 2)]
    rw [div_one]
  rw [intervalIntegral.integral_add I C0,D]
  have C1:IntervalIntegrable (fun t:ℝ=>-t^2+2*t) volume 0 1:=(by fun_prop : Continuous (fun t:ℝ=>-t^2+2*t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub C1 intervalIntegrable_const,
    intervalIntegral.integral_add (by exact (by fun_prop : Continuous (fun t:ℝ=>-t^2)).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous (fun t:ℝ=>2*t)).intervalIntegrable _ _),
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  rw [integral_pow,integral_id,intervalIntegral.integral_const]
  norm_num <;> ring_nf <;> simp

theorem actual_constant_radial_entropy_small_amplitude_coefficient {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (M : ℝ):
    Tendsto (fun eps:ℝ=>(sInf (range (fun u:periodicPhysicalClosure H P=>
      actualExactWeakGeneralizedEntropy H P (actualAffineStateEntropy
        (generalRadialDiskForce (prescribed_constant_radial_source M))) u eps)))/eps)
      (𝓝[>] 0) (𝓝 (-π*M^2*(2*log 2-4/3))) := by
  have A:=actual_radial_entropy_infimum_small_amplitude_limit H P (prescribed_constant_radial_source M)
  rw [constant_radial_unit_norm_integral M] at A
  have B:-π*(M^2*(2*log 2-4/3))=-π*M^2*(2*log 2-4/3):=by ring
  rwa [B] at A

#print axioms actual_constant_radial_entropy_small_amplitude_coefficient
end AdS4CFT3.DiskQES.Angular
