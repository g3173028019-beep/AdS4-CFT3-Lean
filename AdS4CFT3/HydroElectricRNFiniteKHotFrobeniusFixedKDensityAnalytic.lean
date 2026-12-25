import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusFixedKDensity
import AdS4CFT3.HydroElectricRNDensityAnalyticCore
/-! Genuine all-entry analytic fixed-K density response near s=0. -/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_fixed_density_analytic {a K ν:ℝ} (ha:0<a) (hot:a<3) {s:ℂ}
    (P:FixedBothPolarDomain a K ha.le hot s):
    AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).energyMetric) s∧
    AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).energyElectric) s∧
    AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).densityMetric) s∧
    AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).densityElectric) s:=by
  obtain ⟨UP,VP⟩:=fixed_polar_analytic_coefficients ha.le hot P.plus
  obtain ⟨UM,VM⟩:=fixed_polar_analytic_coefficients ha.le hot P.minus
  have A:AnalyticAt ℂ (fun z=>-fixedPolarResponse a K (rootP a K) ha.le hot z) s:=(VP.neg.div UP P.plusNZ).neg
  have B:AnalyticAt ℂ (fun z=>-fixedPolarResponse a K (rootM a K) ha.le hot z) s:=(VM.neg.div UM P.minusNZ).neg
  exact density_trace_analytic A B (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)

theorem actual_fixed_density_polefree_disk {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K):
    ∃δ:ℝ,0<δ∧∀s∈ball (0:ℂ) δ,
      FixedBothPolarDomain a K ha.le hot s∧
      AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).energyMetric) s∧
      AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).energyElectric) s∧
      AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).densityMetric) s∧
      AnalyticAt ℂ (fun z=>(fixedDensityCurve a K ν ha.le hot z).densityElectric) s:=by
  obtain ⟨δ,D,H⟩:=fixed_both_polar_no_pole_disk ha hot K0
  exact ⟨δ,D,fun s S=>⟨H s S,actual_fixed_density_analytic ha hot (H s S)⟩⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
