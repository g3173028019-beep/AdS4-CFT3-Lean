import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix
import AdS4CFT3.ThermalHairHomogeneousStaticThermalResponseAlgebra

/-!
# Genuine finite-hair fixed-temperature scalar and entropy response

The actual physical temperature and Robin scalar source
map is the exact two-column matrix built from global
regular static Einstein–KG solutions and strong BF
traces. Here connect it to the matrix inversion, so
a nonzero determinant yields actual unique physical
tip controls for any prescribed δT, δj, and yields
the actual scalar response. The Maxwell mixed relation
follows from the verified radial sourced reciprocity
with precisely the physical scaling γ Vol/(4πG).
This is a linearized static statement, not a claim
about a globally integrable nonlinear free energy or
dynamical stability at determinant zero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
def thermalSourceMatrix (k d₀ l p₀ κ:ℝ):ThermalSourceMatrix:=
  ⟨M.temperatureScalar k d₀ l p₀,M.temperatureThermal k d₀ l p₀,
    M.boundary.robinScalar κ,M.boundary.robinThermal κ,M.boundary.αa,M.boundary.αJ⟩

theorem thermal_matrix_temperature (k d₀ l p₀ κ:ℝ) (a J:ℂ):
    (M.thermalSourceMatrix k d₀ l p₀ κ).temp a J=M.temperature k d₀ l p₀ a J:=by
  unfold thermalSourceMatrix ThermalSourceMatrix.temp temperature
  ring

theorem thermal_matrix_scalar_source (k d₀ l p₀ κ:ℝ) (a J:ℂ):
    (M.thermalSourceMatrix k d₀ l p₀ κ).source a J=M.boundary.source κ a J:=by
  rw [M.boundary.source_linear]
  unfold thermalSourceMatrix ThermalSourceMatrix.source
  ring

theorem thermal_matrix_scalar_response (k d₀ l p₀ κ:ℝ) (a J:ℂ):
    (M.thermalSourceMatrix k d₀ l p₀ κ).alpha a J=M.boundary.alpha a J:=by
  unfold thermalSourceMatrix ThermalSourceMatrix.alpha StaticBoundaryMatrix.alpha
  ring

theorem actual_fixed_temperature_and_source_solution
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ:ℝ) (t j:ℂ) (ne:(M.thermalSourceMatrix A.k d₀ l p₀ κ).det≠0):
    let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
    ∃α β uH:ℂ,∃v ρ:ℝ→ℂ,
      ActualStaticMetricSolution P (C.seed t j) (C.charge t j) α β uH v ρ∧
      (κ:ℂ)*α-β=j∧
      Tendsto (fun r=>(actualStaticGravityVariation P (C.charge t j) v ρ r+
        ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*C.charge t j/((A.k:ℂ)*(P.R:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]P.R) (𝓝 t)∧
      α=C.alpha (C.seed t j) (C.charge t j):=by
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  obtain ⟨α,β,v,ρ,H,_,_⟩:=A.actual_static_independent_metric_solution B T (C.seed t j) (C.charge t j)
  obtain ⟨e,f⟩:=M.boundary.actual_BF_unique A B T H.scalar H.BF
  obtain ⟨t0,j0⟩:=C.inverse_correct ne t j
  have UV:=M.actual_temperature_trace A B T H
  rw [←M.thermal_matrix_temperature A.k d₀ l p₀ κ,t0] at UV
  have source:(κ:ℂ)*α-β=j:=by
    rw [e,f,←StaticBoundaryMatrix.source,←M.thermal_matrix_scalar_source A.k d₀ l p₀ κ,j0]
  exact ⟨α,β,_,v,ρ,H,source,UV,e.trans (M.thermal_matrix_scalar_response A.k d₀ l p₀ κ _ _).symm⟩

theorem actual_entropy_scalar_Maxwell_reciprocity
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (gn:G≠0):
    let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
    ((vol/(G*A.k):ℝ):ℂ)*C.chargeSourceAtFixedTemperature=
      ((P.g*staticThermalEnergyScale vol G:ℝ):ℂ)*C.alphaTemperatureAtFixedSource:=by
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  have R:=M.actual_temperature_scalar_reciprocity A B T κ
  unfold staticHawkingTemperature at R
  push_cast at R
  have R':C.tA=(P.g:ℂ)*(A.k:ℂ)/(4*(Real.pi:ℂ))*(C.αA*C.jJ-C.αJ*C.jA):=by
    change M.temperatureScalar A.k d₀ l p₀=(P.g:ℂ)*(A.k:ℂ)/(4*(Real.pi:ℂ))*
      (M.boundary.αa*M.boundary.robinThermal κ-M.boundary.αJ*M.boundary.robinScalar κ)
    linear_combination R
  have H:=C.maxwell_mixed_response (k:=A.k) (γ:=P.g) (vol:=vol) (G:=G) T.gravity.ne' gn R'
  unfold staticThermalEnergyScale
  push_cast at H ⊢
  convert H using 1 <;> ring

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_fixed_temperature_and_source_solution
#print axioms StaticMetricBasis.actual_entropy_scalar_Maxwell_reciprocity
end AdS4CFT3.Scalar.Thermal.Homogeneous
