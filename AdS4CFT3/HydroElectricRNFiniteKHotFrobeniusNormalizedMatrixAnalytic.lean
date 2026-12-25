import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedMatrixCore
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem normalized_density_analytic {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈normalizedMatrixDomain a K ha.le hot) (ν:ℝ):
    AnalyticAt ℂ (fun z=>(normalizedDensities a K ν ha.le hot z).energyMetric) s∧
    AnalyticAt ℂ (fun z=>(normalizedDensities a K ν ha.le hot z).energyElectric) s∧
    AnalyticAt ℂ (fun z=>(normalizedDensities a K ν ha.le hot z).densityMetric) s∧
    AnalyticAt ℂ (fun z=>(normalizedDensities a K ν ha.le hot z).densityElectric) s:=by
  obtain ⟨rp,rm⟩:=roots ha.le K0.le
  obtain ⟨UP,VP⟩:=normalized_polar_analytic ha hot K0 rp
  obtain ⟨UM,VM⟩:=normalized_polar_analytic ha hot K0 rm
  have X:AnalyticAt ℂ (fun z=>-normalizedPolarResponse a K (rootP a K) ha.le hot z) s:=
    ((VP s S.1).neg.div (UP s S.1) S.2.1).neg
  have Y:AnalyticAt ℂ (fun z=>-normalizedPolarResponse a K (rootM a K) ha.le hot z) s:=
    ((VM s S.1).neg.div (UM s S.1) S.2.2).neg
  exact density_trace_analytic X Y _ _ _ _ _


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
