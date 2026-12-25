import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalTransportUV
import AdS4CFT3.HydroElectricRNDyonicThermalACStationaryUnits
/-!
# Actual causal thermal limit compared to the archived stationary row interface

The new actual AC bulk and UV transport functions converge
to the exact two spatial stationary transport rows, supplied
here as the explicit conclusions of the archived
DyonicEquilibrium.CompactDC.Dictionary.physical_transport
interface after unit-horizon calibration. This module
requires no recompilation of that large historical radial
dependency chain. The AC realization and convergence
are newly checked; the stationary physical row premises
remain explicitly stated and separately archived.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ThermalAC

theorem actual_hot_thermal_stationary_interface {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ)
    (ma:μ^2=a) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (E Z J Q:ℂ)
    (Jrow:J=((physicalN μ c/physicalB μ b:ℝ):ℂ)*stationaryR E+
      ((stationaryTheta μ/physicalB μ b:ℝ):ℂ)*stationaryR Z)
    (Qrow:Q=((stationaryTheta μ/physicalB μ b:ℝ):ℂ)*stationaryR E+
      (((stationaryTheta μ)^2:ℝ):ℂ)/(((physicalN μ c)^2+(physicalB μ b)^2:ℝ):ℂ)*
        (Z+((physicalN μ c/physicalB μ b:ℝ):ℂ)*stationaryR Z)):
    let Ex:ℂ:=(E.re:ℂ)
    let Ey:ℂ:=(E.im:ℂ)
    let Zx:ℂ:=(Z.re:ℂ)
    let Zy:ℂ:=(Z.im:ℂ)
    Tendsto (fun s=>thermoJX ha.le hot μ c b Ex Ey Zx Zy s+I*thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 J)∧
    Tendsto (fun s=>thermoQX ha.le hot μ c b Ex Ey Zx Zy s+I*thermoQY ha.le hot μ c b Ex Ey Zx Zy s)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 Q):=by
  let Ex:ℂ:=(E.re:ℂ)
  let Ey:ℂ:=(E.im:ℂ)
  let Zx:ℂ:=(Z.re:ℂ)
  let Zy:ℂ:=(Z.im:ℂ)
  obtain ⟨X,Y,P,R⟩:=actual_hot_thermal_transport_DC_limit ha hot μ0 ma angle b0 Ex Ey Zx Zy
  obtain ⟨j,q⟩:=actual_DC_matches_stationary_rows μ0.ne' b0 angle E Z J Q Jrow Qrow
  have G:=actual_optical_green_static ha.le hot
  have D:=actual_hot_incoherent_value ha.le hot
  rw [←thermalAC_gamma_matches ma] at G D
  have J0:thermoJX ha.le hot μ c b Ex Ey Zx Zy 0+I*thermoJY ha.le hot μ c b Ex Ey Zx Zy 0=J:=by
    unfold thermoJX thermoJY
    rw [G]
    exact j
  have Q0:thermoQX ha.le hot μ c b Ex Ey Zx Zy 0+I*thermoQY ha.le hot μ c b Ex Ey Zx Zy 0=Q:=by
    unfold thermoQX thermoQY
    rw [G,D]
    exact q
  have Jl:=X.add (Y.const_mul I)
  have Ql:=P.add (R.const_mul I)
  rw [J0] at Jl
  rw [Q0] at Ql
  exact ⟨Jl,Ql⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
