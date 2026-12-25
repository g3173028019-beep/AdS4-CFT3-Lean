import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentPartner
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundPartner
import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
/-!
# Actual joint continued two-source longitudinal density response
The original EJL boundary trace dictionary is populated by
the same two true continued ingoing masters. Away from either
genuine Robin zero, arbitrary metric/electric invariant sources
have actual regular polar fields realizing all four density
readouts. The continuation equals the original causal response
where their domains overlap.
-/
noncomputable section
set_option maxHeartbeats 175000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def continuedDensityCurve (a K ν:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):Readout:=
  AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
    (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (-soundContinuedPolar a K ha hot s) (-incoherentContinuedPolar a K ha hot s)

theorem continued_density_causal {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha.le hot)
    (Q:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (N:soundRobinSource a K ha.le hot s≠0) (M:incoherentRobinSource a K ha.le hot s≠0)
    (S:s∈closedRight):
    continuedDensityCurve a K ν ha.le hot s=Polar.densityResponse ha.le hot K0 S ν:=by
  unfold continuedDensityCurve Polar.densityResponse
  rw [actual_sound_continued_causal ha hot K0 P S N,actual_incoherent_continued_causal ha hot K0 Q S M]
  simp only [Polar.response,neg_neg]
  rfl

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
