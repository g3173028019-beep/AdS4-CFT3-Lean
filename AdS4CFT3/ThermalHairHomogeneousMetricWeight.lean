import AdS4CFT3.ThermalHairHomogeneousPhysicalBFEulerSystem

/-! Exact real metric weight derivative of the actual homogeneous Euler system. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def radialBFMetricWeight (P:PhysicalWeylProblem) (r:ℝ):ℝ:=P.s r/r^2

theorem actual_BF_metric_weight_derivative (B:WeylBackground P)
    {r:ℝ} (hr:P.R<r):
    HasDerivAt (radialBFMetricWeight P)
      (-homogeneousBFDrift P r*radialBFMetricWeight P r/r) r:=by
  have rp:=B.exterior.radius.trans hr
  have JC:HasDerivAt (realLift P.s) (deriv (realLift P.s) r) r:=(B.geom.speed r hr).differentiableAt.hasDerivAt
  have JR:HasDerivAt P.s (deriv (realLift P.s) r).re r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r JC
  have J:=JR.fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 rp.ne')
  apply J.congr_deriv
  have e:=congrArg Complex.re (actual_homogeneous_euler_drift_readout B hr)
  have sn:P.s r≠0:=Complex.ofReal_ne_zero.mp (B.geom.nonzeroSpeed r hr)
  have A:homogeneousBFDrift P r=2-r*(deriv (realLift P.s) r).re/P.s r:=by
    simpa only [Complex.ofReal_re,Complex.sub_re,Complex.div_ofReal_re,Complex.mul_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.re_ofNat] using e
  rw [radialBFMetricWeight,A]
  simp only [Pi.pow_apply]
  field_simp [rp.ne',sn] <;> ring

theorem actual_BF_metric_weight_converges (B:WeylBackground P):
    Tendsto (radialBFMetricWeight P) atTop (𝓝 1):=by
  change Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1)
  simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
    (tendsto_pi_nhds.mp B.exterior.uv) 1

#print axioms actual_BF_metric_weight_derivative
end AdS4CFT3.Scalar.Thermal.Homogeneous
