import AdS4CFT3.HydroElectricRNDyonicThermalACContinuity
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalIncoherent
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicDC
/-!
# The actual hot RN all-angle thermoelectric response curves

Use the true optical Green function and its genuine
pole-subtracted radial moment. The electric, heat and
energy curves have a common nonvanishing magnetic
denominator on the whole closed causal domain including
zero. They retain all local Ward and magnetization terms.
Their closed-domain limits therefore come from a single
physical optical coefficient, not independent transport
data or an assumed low-frequency expansion.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open HomogeneousStatic

lemma thermal_gamma_calibration {μ a:ℝ} (ma:μ^2=a):
    ThermalAC.γ μ=(gamma a:ℂ):=by
  have E:(μ:ℂ)^2=(a:ℂ):=by exact_mod_cast ma
  unfold ThermalAC.γ ThermalAC.w gamma
  rw [E]
  push_cast
  rfl

lemma thermal_den_identity {a:ℝ} (ha:0≤a) (hot:a<3) (c b:ℝ) (s:ℂ):
    ThermalAC.denom c b s (opticalGreen a ha hot s)=hotDyonicDen a ha hot c b s:=rfl

def thermoJX {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportJX μ c b s (opticalGreen a ha hot s) Ex Ey Zx Zy
def thermoJY {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportJY μ c b s (opticalGreen a ha hot s) Ex Ey Zx Zy
def thermoQX {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportQX μ c b s (opticalGreen a ha hot s) (hotIncoherentCurve a ha hot s) Ex Ey Zx Zy
def thermoQY {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportQY μ c b s (opticalGreen a ha hot s) (hotIncoherentCurve a ha hot s) Ex Ey Zx Zy

theorem hot_thermal_curves_closed {a:ℝ} (ha:0<a) (hot:a<3) (μ:ℝ) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    ContinuousOn (thermoJX ha.le hot μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (thermoJY ha.le hot μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (thermoQX ha.le hot μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (thermoQY ha.le hot μ c b Ex Ey Zx Zy) closedRight:=
  ThermalAC.transport_curves_closed (actual_optical_green_regular ha.le hot).1
    (actual_hot_incoherent_closed ha.le hot) μ c b
    (fun s S=>actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S) Ex Ey Zx Zy

theorem actual_hot_thermal_DC_values {μ a:ℝ} (μ0:0<μ) (ma:μ^2=a) (ha:0<a) (hot:a<3)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    thermoJX ha.le hot μ c b Ex Ey Zx Zy 0=
      -(c:ℂ)/(b:ℂ)*Ey-ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zy∧
    thermoJY ha.le hot μ c b Ex Ey Zx Zy 0=
      (c:ℂ)/(b:ℂ)*Ex+ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Zx∧
    thermoQX ha.le hot μ c b Ex Ey Zx Zy 0=
      -ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Ey+
        (ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*Zx-
        (c:ℂ)/(b:ℂ)*(ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*Zy∧
    thermoQY ha.le hot μ c b Ex Ey Zx Zy 0=
      ThermalAC.thermalWork μ/(2*(μ:ℂ)*(b:ℂ))*Ex+
        (ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*Zy+
        (c:ℂ)/(b:ℂ)*(ThermalAC.thermalWork μ)^2/(4*(μ:ℂ)^2)*Zx:=by
  have G:=actual_optical_green_static ha.le hot
  have I:=actual_hot_incoherent_value ha.le hot
  rw [←thermal_gamma_calibration ma] at G I
  unfold thermoJX thermoJY thermoQX thermoQY
  rw [G,I]
  obtain ⟨J,K⟩:=ThermalAC.dc_charge_transport μ0.ne' b0 angle Ex Ey Zx Zy
  obtain ⟨P,Q⟩:=ThermalAC.dc_heat_transport μ0.ne' b0 angle Ex Ey Zx Zy
  exact ⟨J,K,P,Q⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
