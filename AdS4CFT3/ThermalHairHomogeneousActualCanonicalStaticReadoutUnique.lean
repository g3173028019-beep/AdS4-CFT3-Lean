import AdS4CFT3.ThermalHairHomogeneousActualStaticStateHessian

/-! # The genuine physical static thermodynamic readouts are independent of the constructed basis

The two independent normalized horizon modes have unique strong BF
coefficients and normalized lapse tip values. Thus using canonical
solutions newly chosen for different exact nonlinear background curves
does not change the thermal or scalar source/state response whenever
the actual physical Weyl background and tip are the same.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M N:StaticMetricBasis P)

theorem actual_canonical_static_boundary_readout_unique
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    N.boundary.αa=M.boundary.αa∧N.boundary.βa=M.boundary.βa∧
      N.boundary.αJ=M.boundary.αJ∧N.boundary.βJ=M.boundary.βJ∧
      N.ρa P.R=M.ρa P.R∧N.ρJ P.R=M.ρJ P.R:=by
  have Ea:=M.boundary.actual_BF_unique A B T N.boundary.scalarColumn N.boundary.scalarBF
  have EJ:=M.boundary.actual_BF_unique A B T N.boundary.thermalColumn N.boundary.thermalBF
  have La:=(N.scalarMetric.actual_static_lapse_linear A B T M.scalarMetric M.thermalMetric).2
  have LJ:=(N.thermalMetric.actual_static_lapse_linear A B T M.scalarMetric M.thermalMetric).2
  have ea:N.boundary.αa=M.boundary.αa:=by simpa [StaticBoundaryMatrix.alpha] using Ea.1
  have ba:N.boundary.βa=M.boundary.βa:=by simpa [StaticBoundaryMatrix.beta] using Ea.2
  have eJ:N.boundary.αJ=M.boundary.αJ:=by simpa [StaticBoundaryMatrix.alpha] using EJ.1
  have bJ:N.boundary.βJ=M.boundary.βJ:=by simpa [StaticBoundaryMatrix.beta] using EJ.2
  exact ⟨ea,ba,eJ,bJ,by simpa using La,by simpa using LJ⟩

theorem actual_canonical_thermal_source_matrix_unique
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    N.thermalSourceMatrix A.k d₀ l p₀ κ=M.thermalSourceMatrix A.k d₀ l p₀ κ:=by
  obtain ⟨ea,ba,eJ,bJ,la,lJ⟩:=M.actual_canonical_static_boundary_readout_unique N A B T
  unfold thermalSourceMatrix temperatureScalar temperatureThermal
    StaticBoundaryMatrix.robinScalar StaticBoundaryMatrix.robinThermal
  rw [ea,ba,eJ,bJ,la,lJ]

theorem actual_canonical_real_state_response_unique
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ vol G:ℝ):
    N.realStateResponse A.k d₀ l p₀ κ vol G=M.realStateResponse A.k d₀ l p₀ κ vol G:=by
  unfold realStateResponse
  rw [M.actual_canonical_thermal_source_matrix_unique N A B T κ]

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_canonical_real_state_response_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
