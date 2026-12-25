import AdS4CFT3.ThermalHairHomogeneousActualCanonicalZeroModeNecessary

/-! A singular true static thermal source matrix produces an actual
regular full Einstein–KG mode with nonzero independent tip data,
both vanishing physical source and moving-horizon temperature. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem StaticMetricBasis.actual_canonical_singular_implies_zero_mode
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P) {τ:ℝ→ℝ}
    (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ:ℝ) (dn:(M.thermalSourceMatrix A.k d₀ l p₀ κ).det=0):
    actualCanonicalStaticZeroMode P A.k κ:=by
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  obtain ⟨a,J,N,T0,J0⟩:=C.thermal_source_zero_kernel_exists dn
  obtain ⟨α,β,v,ρ,H,_,_⟩:=A.actual_static_independent_metric_solution B T a J
  have E:=M.actual_temperature_trace A B T H
  have T1:M.temperature A.k d₀ l p₀ a J=0:=(M.thermal_matrix_temperature A.k d₀ l p₀ κ a J).symm.trans T0
  rw [T1] at E
  obtain ⟨e,f⟩:=M.boundary.actual_BF_unique A B T H.scalar H.BF
  have j0:(κ:ℂ)*α-β=0:=by
    rw [e,f,←StaticBoundaryMatrix.source,←M.thermal_matrix_scalar_source A.k d₀ l p₀ κ]
    exact J0
  exact ⟨a,J,α,β,_,v,ρ,N,H,j0,E⟩

theorem StaticMetricBasis.actual_canonical_zero_mode_iff_singular
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P) {τ:ℝ→ℝ}
    (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    actualCanonicalStaticZeroMode P A.k κ↔(M.thermalSourceMatrix A.k d₀ l p₀ κ).det=0:=
  ⟨M.actual_canonical_zero_mode_implies_singular A B T κ,
    M.actual_canonical_singular_implies_zero_mode A B T κ⟩

#print axioms StaticMetricBasis.actual_canonical_zero_mode_iff_singular
end AdS4CFT3.Scalar.Thermal.Homogeneous
