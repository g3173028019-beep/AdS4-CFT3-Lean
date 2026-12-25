import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalSusceptibility
import AdS4CFT3.ThermalHairHomogeneousStaticRobinCriticalAlgebra

/-!
# Canonical and fixed-radius Robin critical couplings are physically distinct

The true nonstatic zero-frequency continuation uses
the unit scalar, zero-charge column alone, with source
κ α_a−β_a. The independent temperature-constrained
static perturbation instead uses determinant
    Δ(κ)=κ (t_a α_J−t_J α_a)−(t_a β_J−t_J β_a).
Both critical values are algebraically explicit once
the true response columns exist. Their difference is
fixed by the exact physical radial Maxwell relation;
it is not generally zero for finite hair. These are
static critical couplings, not an assertion that each
critical point changes dynamical spectral stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
def robinControls (k d₀ l p₀:ℝ):ThermalRobinControls:=
  ⟨M.temperatureScalar k d₀ l p₀,M.temperatureThermal k d₀ l p₀,M.boundary.αa,M.boundary.βa,
    M.boundary.αJ,M.boundary.βJ⟩
def thermalDirichletDet (k d₀ l p₀:ℝ):ℂ:=(M.robinControls k d₀ l p₀).dirDet
def thermalResponseDet (k d₀ l p₀:ℝ):ℂ:=(M.robinControls k d₀ l p₀).responseDet
def canonicalCriticalRobin (k d₀ l p₀:ℝ):ℂ:=(M.robinControls k d₀ l p₀).canonicalCritical
def constrainedCriticalRobin:ℂ:=M.boundary.βa/M.boundary.αa
def scalarChargeBFDet:ℂ:=M.boundary.βa*M.boundary.αJ-M.boundary.αa*M.boundary.βJ

theorem actual_thermal_matrix_eq_robin (k d₀ l p₀ κ:ℝ):
    M.thermalSourceMatrix k d₀ l p₀ κ=(M.robinControls k d₀ l p₀).matrix κ:=rfl

theorem actual_thermal_det_affine (k d₀ l p₀ κ:ℝ):
    (M.thermalSourceMatrix k d₀ l p₀ κ).det=(κ:ℂ)*M.thermalDirichletDet k d₀ l p₀-
      M.thermalResponseDet k d₀ l p₀:=
  (M.robinControls k d₀ l p₀).det_affine κ

theorem actual_canonical_det_zero_iff (k d₀ l p₀ κ:ℝ) (ne:M.thermalDirichletDet k d₀ l p₀≠0):
    (M.thermalSourceMatrix k d₀ l p₀ κ).det=0↔(κ:ℂ)=M.canonicalCriticalRobin k d₀ l p₀:=
  (M.robinControls k d₀ l p₀).canonical_zero_iff ne κ

theorem actual_constrained_source_zero_iff (κ:ℝ) (ne:M.boundary.αa≠0):
    M.boundary.robinScalar κ=0↔(κ:ℂ)=M.constrainedCriticalRobin:=
  (M.robinControls 0 0 0 0).constrained_zero_iff ne κ

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_canonical_det_zero_iff
end AdS4CFT3.Scalar.Thermal.Homogeneous
