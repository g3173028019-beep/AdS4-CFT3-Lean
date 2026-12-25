import AdS4CFT3.HydroElectricRNDyonicThermalACDCValues
/-!
# Thermal heat matrix's exact electric-source linearity

The actual pole-regularized heat-current readout is affine
in its two electric sources at fixed thermal drives.
Decompose the same response into its two electric columns
plus the fixed-electric thermal column. This permits
frequency-dependent open-circuit voltages to be inserted
without imposing a separate regularity axiom.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

theorem thermal_heat_electric_columns (μ c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):
    transportQX μ c b s G Iq Ex Ey Zx Zy=
      transportQX μ c b s G Iq 1 0 0 0*Ex+
      transportQX μ c b s G Iq 0 1 0 0*Ey+
      transportQX μ c b s G Iq 0 0 Zx Zy∧
    transportQY μ c b s G Iq Ex Ey Zx Zy=
      transportQY μ c b s G Iq 1 0 0 0*Ex+
      transportQY μ c b s G Iq 0 1 0 0*Ey+
      transportQY μ c b s G Iq 0 0 Zx Zy:=by
  unfold transportQX transportQY rawHeatX rawHeatY rawEnergyX rawEnergyY rawJX rawJY normElectric
  constructor <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
