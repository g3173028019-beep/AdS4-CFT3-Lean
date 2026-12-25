import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalZeroMode
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalSusceptibility

/-! A source-free canonical static mode has genuinely nonzero physical
tip data in the kernel of the actual independently computed source matrix. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem StaticMetricBasis.actual_canonical_zero_mode_implies_singular
    {P:PhysicalWeylProblem} (M:StaticMetricBasis P) {τ:ℝ→ℝ}
    (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ:ℝ) (Z:actualCanonicalStaticZeroMode P A.k κ):
    (M.thermalSourceMatrix A.k d₀ l p₀ κ).det=0:=by
  obtain ⟨a,J,α,β,uH,v,ρ,N,V,Z0,H⟩:=Z
  have E:=M.actual_temperature_trace A B T V
  have tmp:M.temperature A.k d₀ l p₀ a J=0:=tendsto_nhds_unique E H
  obtain ⟨e,f⟩:=M.boundary.actual_BF_unique A B T V.scalar V.BF
  have j0:M.boundary.source κ a J=0:=by
    unfold StaticBoundaryMatrix.source
    rwa [←e,←f]
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  have t0:C.temp a J=0:=(M.thermal_matrix_temperature A.k d₀ l p₀ κ a J).trans tmp
  have q0:C.source a J=0:=(M.thermal_matrix_scalar_source A.k d₀ l p₀ κ a J).trans j0
  exact C.thermal_source_nonzero_kernel_iff_singular.mp ⟨a,J,N,t0,q0⟩

#print axioms StaticMetricBasis.actual_canonical_zero_mode_implies_singular
end AdS4CFT3.Scalar.Thermal.Homogeneous
