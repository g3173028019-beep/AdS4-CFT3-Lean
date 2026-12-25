import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalOpenCircuit
import AdS4CFT3.HydroElectricRNDyonicThermalACHeatLinearity
/-!
# Actual measured open-circuit heat response and its arbitrary-path DC limit

Use the true open-circuit electric voltages from the
same physical two-source current block, inserted into
the actual heat matrix. Its exact electric-source linearity
shows that all entries remain continuous at s=0 when the
electric density and magnetic field are nonzero. The
limiting heat coefficients are the standard open-circuit
ones rather than the fixed-electric-field coefficients.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical

theorem hot_open_heat_closed {a:ℝ} (ha:0<a) (hot:a<3) (μ:ℝ) {c b:ℝ}
    (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0) (Zx Zy:ℂ):
    ContinuousOn (hotOpenQX ha.le hot μ c b Zx Zy) closedRight∧
    ContinuousOn (hotOpenQY ha.le hot μ c b Zx Zy) closedRight:=by
  obtain ⟨X,Y⟩:=hot_open_voltages_closed ha hot μ angle c0 b0 Zx Zy
  obtain ⟨_,_,A,B⟩:=hot_thermal_curves_closed ha hot μ angle b0 1 0 0 0
  obtain ⟨_,_,C,D⟩:=hot_thermal_curves_closed ha hot μ angle b0 0 1 0 0
  obtain ⟨_,_,P,Q⟩:=hot_thermal_curves_closed ha hot μ angle b0 0 0 Zx Zy
  have F:hotOpenQX ha.le hot μ c b Zx Zy=
      fun s=>thermoQX ha.le hot μ c b 1 0 0 0 s*hotOpenEX ha.le hot μ c b Zx Zy s+
        thermoQX ha.le hot μ c b 0 1 0 0 s*hotOpenEY ha.le hot μ c b Zx Zy s+
        thermoQX ha.le hot μ c b 0 0 Zx Zy s:=by
    funext s
    exact (ThermalAC.thermal_heat_electric_columns μ c b s (opticalGreen a ha.le hot s)
      (hotIncoherentCurve a ha.le hot s) (hotOpenEX ha.le hot μ c b Zx Zy s)
      (hotOpenEY ha.le hot μ c b Zx Zy s) Zx Zy).1
  have H:hotOpenQY ha.le hot μ c b Zx Zy=
      fun s=>thermoQY ha.le hot μ c b 1 0 0 0 s*hotOpenEX ha.le hot μ c b Zx Zy s+
        thermoQY ha.le hot μ c b 0 1 0 0 s*hotOpenEY ha.le hot μ c b Zx Zy s+
        thermoQY ha.le hot μ c b 0 0 Zx Zy s:=by
    funext s
    exact (ThermalAC.thermal_heat_electric_columns μ c b s (opticalGreen a ha.le hot s)
      (hotIncoherentCurve a ha.le hot s) (hotOpenEX ha.le hot μ c b Zx Zy s)
      (hotOpenEY ha.le hot μ c b Zx Zy s) Zx Zy).2
  rw [F,H]
  exact ⟨((A.mul X).add (C.mul Y)).add P,((B.mul X).add (D.mul Y)).add Q⟩

theorem actual_hot_open_heat_values {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {c b:ℝ} (c0:c≠0) (b0:b≠0) (angle:c^2+b^2=1) (Zx Zy:ℂ):
    hotOpenQX ha.le hot μ c b Zx Zy 0=
      (ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zx+(b:ℂ)/(c:ℂ)*Zy)∧
    hotOpenQY ha.le hot μ c b Zx Zy 0=
      (ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zy-(b:ℂ)/(c:ℂ)*Zx):=by
  have G:=actual_optical_green_static ha.le hot
  have I:=actual_hot_incoherent_value ha.le hot
  rw [←thermalAC_gamma_matches ma] at G I
  unfold hotOpenQX hotOpenQY
  rw [G,I]
  exact ThermalAC.dc_measured_open_heat μ0.ne' c0 b0 angle Zx Zy

theorem actual_hot_open_thermal_DC_limits {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {c b:ℝ} (c0:c≠0) (b0:b≠0) (angle:c^2+b^2=1) (Zx Zy:ℂ):
    Tendsto (hotOpenEX ha.le hot μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-ThermalAC.thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zx))∧
    Tendsto (hotOpenEY ha.le hot μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-ThermalAC.thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zy))∧
    Tendsto (hotOpenQX ha.le hot μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zx+(b:ℂ)/(c:ℂ)*Zy)))∧
    Tendsto (hotOpenQY ha.le hot μ c b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*(Zy-(b:ℂ)/(c:ℂ)*Zx))):=by
  obtain ⟨X,Y⟩:=hot_open_voltages_closed ha hot μ angle c0 b0 Zx Zy
  obtain ⟨P,Q⟩:=hot_open_heat_closed ha hot μ angle c0 b0 Zx Zy
  obtain ⟨x,y⟩:=actual_hot_open_voltage_values ha hot μ0 ma c0 b0 angle Zx Zy
  obtain ⟨p,q⟩:=actual_hot_open_heat_values ha hot μ0 ma c0 b0 angle Zx Zy
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have X':=(X 0 Z).tendsto.mono_left F
  have Y':=(Y 0 Z).tendsto.mono_left F
  have P':=(P 0 Z).tendsto.mono_left F
  have Q':=(Q 0 Z).tendsto.mono_left F
  rw [x] at X'
  rw [y] at Y'
  rw [p] at P'
  rw [q] at Q'
  exact ⟨X',Y',P',Q'⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
