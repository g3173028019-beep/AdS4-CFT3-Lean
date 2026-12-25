import AdS4CFT3.ThermalHairPolarDynamicMixedUVRates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Actual BF log-to-power margin at arbitrary renormalization scale

The physical r^(3/2) weight dominates r log(r/μ) for any fixed μ>0.
This is the exact margin needed for the nonzero logarithmic source
and finite-hair metric-scalar cross terms.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Real Filter
open scoped Topology

theorem actual_mixed_log_ratio {μ:ℝ} (mp:0<μ):
    Tendsto (fun r:ℝ=>dynBFLog μ r*((r:ℂ)/dynBFWeight r)) atTop (𝓝 0):=by
  have A:Tendsto (fun r:ℝ=>Real.log r/r^(1/2:ℝ)) atTop (𝓝 0):=
    (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
  have B:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num))
  have X:=A.sub (B.const_mul (Real.log μ))
  have H:Tendsto (fun r:ℝ=>Real.log (r/μ)/Real.sqrt r) atTop (𝓝 0):=by
    apply (show Tendsto (fun r:ℝ=>Real.log r/r^(1/2:ℝ)-Real.log μ*(r^(1/2:ℝ))⁻¹)
      atTop (𝓝 0) by simpa using X).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [Real.sqrt_eq_rpow,Real.log_div rp.ne' mp.ne']
    ring
  have E:= (Complex.continuous_ofReal.tendsto (0:ℝ)).comp H
  apply (show Tendsto (fun r:ℝ=>((Real.log (r/μ)/Real.sqrt r:ℝ):ℂ)) atTop (𝓝 (0:ℂ)) by
    simpa only [Function.comp_def,Complex.ofReal_zero] using E).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  dsimp [dynBFLog,dynBFWeight]
  rw [Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr rp).ne']

theorem actual_mixed_boundary_weight {μ:ℝ} (mp:0<μ):
    LogBoundaryWeight (dynBFLog μ) dynBFWeight:=
  ⟨actual_BF_boundary_weight mp,actual_BF_log_real μ,actual_mixed_log_ratio mp⟩

#print axioms actual_mixed_boundary_weight
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
