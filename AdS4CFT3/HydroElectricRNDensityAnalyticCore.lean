import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
import Mathlib.Analysis.Analytic.Constructions
/-! # Fixed physical CFT density trace is analytic in two analytic masters -/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem density_trace_analytic {x y:ℂ→ℂ} {s:ℂ}
    (X:AnalyticAt ℂ x s) (Y:AnalyticAt ℂ y s) (a K ν c e:ℂ):
    AnalyticAt ℂ (fun z=>(response a K ν c e (x z) (y z)).energyMetric) s∧
    AnalyticAt ℂ (fun z=>(response a K ν c e (x z) (y z)).energyElectric) s∧
    AnalyticAt ℂ (fun z=>(response a K ν c e (x z) (y z)).densityMetric) s∧
    AnalyticAt ℂ (fun z=>(response a K ν c e (x z) (y z)).densityElectric) s:=by
  unfold response
  exact ⟨analyticAt_const.mul ((analyticAt_const.mul X).sub (analyticAt_const.mul Y)),
    analyticAt_const.mul (X.sub Y),
    analyticAt_const.add (analyticAt_const.mul (Y.sub X)),
    ((analyticAt_const.mul Y).sub (analyticAt_const.mul X)).div_const⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
