import AdS4CFT3.HydroElectricRNFiniteKExtremalThermalPhysicalBulk
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalTransportUV
/-!
# Actual normalized extremal thermal metric-source transport through DC

The extremal optical threshold is the same genuine Darboux
field; its continuous incoherent extension vanishes at zero.
For nonzero magnetic angle, the normalized gravitational
source ζ=−s B_i and physical electric sources thus have a
continuous closed-causal response with the exact local
magnetization subtractions. The charge Hall coefficient
survives, while the two heat responses and thermoelectric
DC responses vanish at zero temperature.

ζ is a Luttinger metric force, not a literal finite
temperature-gradient ratio ∇T/T at T=0.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open HomogeneousOptical

def extThermalJX (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportJX μ c b s (thresholdOpticalGreen s) Ex Ey Zx Zy
def extThermalJY (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportJY μ c b s (thresholdOpticalGreen s) Ex Ey Zx Zy
def extThermalQX (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportQX μ c b s (thresholdOpticalGreen s) (thresholdOpticalIncoherent s) Ex Ey Zx Zy
def extThermalQY (μ c b:ℝ) (Ex Ey Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.transportQY μ c b s (thresholdOpticalGreen s) (thresholdOpticalIncoherent s) Ex Ey Zx Zy

theorem actual_extremal_normalized_thermal_transport {μ:ℝ} (μ0:0<μ) (ma:μ^2=3)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    ActualHotThermalTransport 3 μ s c b Ex Ey Zx Zy
      (extThermalJX μ c b Ex Ey Zx Zy s) (extThermalJY μ c b Ex Ey Zx Zy s)
      (extThermalQX μ c b Ex Ey Zx Zy s) (extThermalQY μ c b Ex Ey Zx Zy s):=by
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,E,ex,ey,jx,jy,qx,qy⟩:=
    (actual_extremal_thermal_bulk μ0 ma S s0 angle b0 Ex Ey Zx Zy).fields
  exact ⟨Lx,Dx,Ly,Dy,X,Y,E,ex,ey,jx.sub_const _,jy.add_const _,
    (qx.sub_const _).sub_const _,(qy.add_const _).add_const _⟩

theorem ext_thermal_curves_closed (μ:ℝ) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    ContinuousOn (extThermalJX μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (extThermalJY μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (extThermalQX μ c b Ex Ey Zx Zy) closedRight∧
    ContinuousOn (extThermalQY μ c b Ex Ey Zx Zy) closedRight:=
  ThermalAC.transport_curves_closed actual_threshold_optical_Green_regular.2
    actual_threshold_incoherent_closed μ c b (fun s S=>ext_threshold_den_nonzero angle b0 S) Ex Ey Zx Zy

theorem ext_thermal_DC_values {μ:ℝ} (μ0:0<μ) (ma:μ^2=3) {c b:ℝ}
    (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    extThermalJX μ c b Ex Ey Zx Zy 0= -(c:ℂ)/(b:ℂ)*Ey∧
    extThermalJY μ c b Ex Ey Zx Zy 0=(c:ℂ)/(b:ℂ)*Ex∧
    extThermalQX μ c b Ex Ey Zx Zy 0=0∧extThermalQY μ c b Ex Ey Zx Zy 0=0:=by
  have G:=extremal_thermal_gamma ma
  have W:ThermalAC.thermalWork μ=0:=by
    have A:(μ:ℂ)^2=3:=by exact_mod_cast ma
    unfold ThermalAC.thermalWork
    rw [A,sub_self]
  obtain ⟨J,K⟩:=ThermalAC.dc_charge_transport μ0.ne' b0 angle Ex Ey Zx Zy
  obtain ⟨P,Q⟩:=ThermalAC.dc_heat_transport μ0.ne' b0 angle Ex Ey Zx Zy
  rw [G,W] at J K P Q
  simp only [zero_div,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by norm_num:2≠0)] at J K P Q
  unfold extThermalJX extThermalJY extThermalQX extThermalQY
  rw [threshold_green_zero,actual_threshold_incoherent_zero]
  norm_num at P Q
  exact ⟨J,K,P,Q⟩

theorem actual_extremal_normalized_thermal_DC_limit {μ:ℝ} (μ0:0<μ) (ma:μ^2=3)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    Tendsto (extThermalJX μ c b Ex Ey Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-(c:ℂ)/(b:ℂ)*Ey))∧
    Tendsto (extThermalJY μ c b Ex Ey Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 ((c:ℂ)/(b:ℂ)*Ex))∧
    Tendsto (extThermalQX μ c b Ex Ey Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0)∧
    Tendsto (extThermalQY μ c b Ex Ey Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
  obtain ⟨X,Y,P,Q⟩:=ext_thermal_curves_closed μ angle b0 Ex Ey Zx Zy
  obtain ⟨x,y,p,q⟩:=ext_thermal_DC_values μ0 ma angle b0 Ex Ey Zx Zy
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

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
