import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedMatrixAnalytic
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedMeromorphicCore
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem normalized_density_meromorphic {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a) (ν:ℝ):
    MeromorphicAt (fun z=>(normalizedDensities a K ν ha.le hot z).energyMetric) s∧
    MeromorphicAt (fun z=>(normalizedDensities a K ν ha.le hot z).energyElectric) s∧
    MeromorphicAt (fun z=>(normalizedDensities a K ν ha.le hot z).densityMetric) s∧
    MeromorphicAt (fun z=>(normalizedDensities a K ν ha.le hot z).densityElectric) s:=by
  obtain ⟨rp,rm⟩:=roots ha.le K0.le
  exact density_trace_meromorphic ((normalized_polar_meromorphic ha hot K0 rp s S).neg)
    ((normalized_polar_meromorphic ha hot K0 rm s S).neg) _ _ _ _ _

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
