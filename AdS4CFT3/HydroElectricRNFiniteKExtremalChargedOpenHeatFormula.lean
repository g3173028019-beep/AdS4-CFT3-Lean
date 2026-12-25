import AdS4CFT3.HydroElectricRNDyonicThermalACExtremalOpenHeatFactor
import AdS4CFT3.HydroElectricRNFiniteKExtremalChargedOpenVoltage
/-!
# Actual charged extremal open-circuit heat contact formula

At nonzero electric and magnetic density the true open
voltages begin quadratically in causal frequency, whereas
the exact heat response begins linearly. Its longitudinal
coefficient is 12ρ_ext independently of the angle, and
the Hall part starts at higher order through (G+1)².
The physical common zero-current bulk and exact
magnetization-subtracted energy dictionary are retained.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

theorem actual_ext_charged_open_heat_factor {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    (c0:c≠0) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (Zx Zy:ℂ):
    extOpenQX μ c b Zx Zy s=
      (4*(μ:ℂ)^2*thresholdOpticalIncoherent s*((b:ℂ)^2*s^2-(c:ℂ)^2*thresholdOpticalGreen s)*Zx+
        4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(thresholdOpticalGreen s+1)^2*Zy)/ThermalAC.denom b c s (thresholdOpticalGreen s)∧
    extOpenQY μ c b Zx Zy s=
      (4*(μ:ℂ)^2*thresholdOpticalIncoherent s*((b:ℂ)^2*s^2-(c:ℂ)^2*thresholdOpticalGreen s)*Zy-
        4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(thresholdOpticalGreen s+1)^2*Zx)/ThermalAC.denom b c s (thresholdOpticalGreen s):=by
  have A:b^2+c^2=1:=by rwa [add_comm]
  exact ThermalAC.actual_extremal_open_heat_factor ma angle (ext_threshold_den_nonzero angle b0 S)
    (ext_threshold_den_nonzero A c0 S) (actual_threshold_incoherent_exact S) Zx Zy


end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
