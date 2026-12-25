import AdS4CFT3.ThermalHairHomogeneousActualStaticBoundaryMatrix
import AdS4CFT3.ThermalHairHomogeneousActualStaticTemperature
import AdS4CFT3.ThermalHairHomogeneousStaticLapseLinearity
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalReciprocity

/-!
# Actual two-control static thermal and Robin source matrix

Use the independent physical normalized static metric
columns (a=1,J=0) and (a=0,J=1), not a presumed
thermodynamic Hessian. Their strong BF scalar source
and genuine moving-horizon temperature derivatives
give a 2x2 source matrix. Its determinant controls
independent fixed-temperature static response. The
scalar-temperature column is related to its BF
determinant by the true sourced radial Wronskian.
This is valid at finite hair and all real κ; inversion
will require the actual determinant nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure StaticMetricBasis (P:PhysicalWeylProblem) where
  boundary : StaticBoundaryMatrix P
  ρa : ℝ→ℂ
  ρJ : ℝ→ℂ
  ua : ℂ
  uJ : ℂ
  scalarMetric : ActualStaticMetricSolution P 1 0 boundary.αa boundary.βa ua boundary.h ρa
  thermalMetric : ActualStaticMetricSolution P 0 1 boundary.αJ boundary.βJ uJ boundary.q ρJ

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
def temperatureScalar (k d₀ l p₀:ℝ):ℂ:=
  actualMovingGravityVariation P k d₀ l 0 1 (M.ρa P.R) p₀/(4*(Real.pi:ℂ))
def temperatureThermal (k d₀ l p₀:ℝ):ℂ:=
  actualMovingGravityVariation P k d₀ l 1 0 (M.ρJ P.R) p₀/(4*(Real.pi:ℂ))
def temperature (k d₀ l p₀:ℝ) (a J:ℂ):ℂ:=
  a*M.temperatureScalar k d₀ l p₀+J*M.temperatureThermal k d₀ l p₀

theorem actual_temperature_trace {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J α β uH:ℂ} {v ρ:ℝ→ℂ} (V:ActualStaticMetricSolution P a J α β uH v ρ):
    Tendsto (fun r=>(actualStaticGravityVariation P J v ρ r+
      ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*J/((A.k:ℂ)*(P.R:ℂ))))/(4*(Real.pi:ℂ)))
      (𝓝[>]P.R) (𝓝 (M.temperature A.k d₀ l p₀ a J)):=by
  have E:=(V.actual_moving_gravity_variation_readout B T).div_const (4*(Real.pi:ℂ))
  have L:=(V.actual_static_lapse_linear A B T M.scalarMetric M.thermalMetric).2
  rw [L] at E
  convert E using 1
  unfold temperature temperatureScalar temperatureThermal actualMovingGravityVariation
  ring

theorem actual_temperature_scalar_reciprocity {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    M.temperatureScalar A.k d₀ l p₀=(P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*
      (M.boundary.αa*M.boundary.robinThermal κ-M.boundary.αJ*M.boundary.robinScalar κ):=by
  have E:=actual_static_thermal_BF_reciprocity A B T M.scalarMetric M.thermalMetric.scalar M.thermalMetric.BF
  have g:(P.g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.gpos.ne'
  have R:M.ρa P.R=(P.g:ℂ)*(M.boundary.βa*M.boundary.αJ-M.boundary.αa*M.boundary.βJ+
      2*(P.R:ℂ)*(p₀:ℂ)):=by
    have e: M.ρa P.R/(P.g:ℂ)=M.boundary.βa*M.boundary.αJ-M.boundary.αa*M.boundary.βJ+2*(P.R:ℂ)*(p₀:ℂ):=by
      linear_combination -E
    apply (div_eq_iff g).mp at e
    linear_combination e
  unfold temperatureScalar actualMovingGravityVariation staticHawkingTemperature
    StaticBoundaryMatrix.robinThermal StaticBoundaryMatrix.robinScalar
  rw [R]
  push_cast
  ring

end StaticMetricBasis

theorem ActualHomogeneousJostData.actual_static_metric_basis_exists
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    Nonempty (StaticMetricBasis P):=by
  obtain ⟨αa,βa,h,ρa,H,_,_⟩:=A.actual_static_independent_metric_solution B T 1 0
  obtain ⟨αJ,βJ,q,ρJ,Q,_,_⟩:=A.actual_static_independent_metric_solution B T 0 1
  exact ⟨⟨⟨h,q,αa,βa,αJ,βJ,H.scalar,Q.scalar,H.BF,Q.BF⟩,ρa,ρJ,_,_,H,Q⟩⟩

#print axioms ActualHomogeneousJostData.actual_static_metric_basis_exists
#print axioms StaticMetricBasis.actual_temperature_scalar_reciprocity
end AdS4CFT3.Scalar.Thermal.Homogeneous
