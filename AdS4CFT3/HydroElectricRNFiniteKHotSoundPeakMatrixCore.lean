import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
/-!
# Acoustic peak matrix from rescaled actual amplitude rows
All nonlocal longitudinal energy and charge response rows
are linear in the two source-normalized radial master
traces. The metric charge contact is affine and must first
be removed. This exact finite-K lemma lets the already proved
four-density sound readout theorem consume the higher
resonant amplitude scale, without reconstructing its algebra.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem sound_amplitude_linear_rows (a K ν p m P M t:ℂ):
    let R:=response a K ν p m P M
    let T:=response a K ν p m (t*P) (t*M)
    T.energyMetric=t*R.energyMetric∧
    T.energyElectric=t*R.energyElectric∧
    T.densityMetric-a/(2*ν*K)=t*(R.densityMetric-a/(2*ν*K))∧
    T.densityElectric=t*R.densityElectric:=by
  dsimp [response]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotShearHydro
