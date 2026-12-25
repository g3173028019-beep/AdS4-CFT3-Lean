import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
import Mathlib.Analysis.Meromorphic.Order
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

lemma density_trace_meromorphic {x y:ℂ→ℂ} {s:ℂ} (X:MeromorphicAt x s) (Y:MeromorphicAt y s)
    (a K ν c e:ℂ):
    MeromorphicAt (fun z=>(AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      a K ν c e (x z) (y z)).energyMetric) s∧
    MeromorphicAt (fun z=>(AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      a K ν c e (x z) (y z)).energyElectric) s∧
    MeromorphicAt (fun z=>(AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      a K ν c e (x z) (y z)).densityMetric) s∧
    MeromorphicAt (fun z=>(AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
      a K ν c e (x z) (y z)).densityElectric) s:=by
  have C (v:ℂ):MeromorphicAt (fun _=>v) s:= (analyticAt_const (v:=v)).meromorphicAt
  unfold AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
  exact ⟨(C _).mul (((C _).mul X).sub ((C _).mul Y)),
    (C _).mul (X.sub Y),
    (C _).add ((C _).mul (Y.sub X)),
    (((C _).mul Y).sub ((C _).mul X)).div (C _)⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
