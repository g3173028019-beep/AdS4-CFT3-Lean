import AdS4CFT3.ThermalHairPolarDynamicActualCompactExterior
import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets

/-!
# Actual compactified UV rates imply the original metric infinity packet

The true coordinate limits D→1, S/r²→1, r²p→0,
and ell→λ+2 are already part of the physical UV
geometry. Their exact original-variable readouts
give all four MetricInfinity conditions, including
the finite compact curvature expression
(r²Z/2−rS)/r→1. No additional boundary-metric
hypothesis is required to construct the actual
WeylBackground from physical UV rates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_metricInfinity_from_UV_rates
    {P:PhysicalWeylProblem}
    (U:PhysicalUVRates P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam)):
    MetricInfinity (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p):=by
  have d:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp U.geometry) 0
  have s:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp U.geometry) 1
  have p:Tendsto (fun r=>r^2*P.p r) atTop (𝓝 0):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp U.geometry) 3
  have ell:Tendsto (fun r=>ellR r (P.d r) (P.s r) (P.Z r) P.lam) atTop (𝓝 (P.lam+2)):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp U.geometry) 2
  have D:Tendsto (realLift P.d) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>(P.d r:ℂ)) atTop (𝓝 1)
    simpa only [Function.comp_def,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp d
  have S:Tendsto (fun r:ℝ=>realLift P.s r/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa only [Function.comp_def,realLift,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp s
  have Q:Tendsto (fun r:ℝ=>(r:ℂ)^2*realLift P.p r) atTop (𝓝 0):=by
    simpa only [Function.comp_def,realLift,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp p
  have E:=(ell.sub (d.const_mul P.lam)).div_const 2
  rw [show (P.lam+2-P.lam*1)/2=1 by ring] at E
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp E
  simp only [Complex.ofReal_one] at T
  refine ⟨S,D,Q,?_⟩
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change (((ellR r (P.d r) (P.s r) (P.Z r) P.lam-P.lam*P.d r)/2:ℝ):ℂ)=_
  unfold ellR realLift
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne'] <;> ring

#print axioms actual_metricInfinity_from_UV_rates
end AdS4CFT3.Scalar.Thermal.Homogeneous
