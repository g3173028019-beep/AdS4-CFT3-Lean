import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalPhysicalBulk
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalCurve
/-!
# Magnetization-subtracted actual UV thermal currents

Each local equilibrium magnetization subtraction is
performed on the true current and heat UV limit from the
same closed covariant bulk solution. This is the fixed
local-contact transport convention which agrees with the
independent stationary boundary dictionary in the DC limit.
No new radial solution is introduced for the subtracted
response and no statement about frequency-dependent
magnetization beyond this local contact is required.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat.Homogeneous DyonicBulk

structure ActualHotThermalTransport (a μ:ℝ) (s:ℂ) (c b:ℝ) (Ex Ey Zx Zy Jx Jy Qx Qy:ℂ):Prop where
  fields:∃Lx Dx Ly Dy:ℝ→ℂ,
    let Bx:=ThermalAC.metricSource s Zx
    let By:=ThermalAC.metricSource s Zy
    let C:=fun u=>rotate (c:ℂ) (-(b:ℂ)) (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy u)
    RegularEF a 0 0 s Lx Dx∧RegularEF a 0 0 s Ly Dy∧
    ActualHomogeneousDyonicClosed a s (c:ℂ) (-(b:ℂ)) Bx By Lx Dx Ly Dy∧
    Tendsto (fun u=>2*scaledBulkEx μ C u+2*(μ:ℂ)*(c:ℂ)*Zx) (𝓝[>](0:ℝ)) (𝓝 Ex)∧
    Tendsto (fun u=>2*scaledBulkEy μ C u+2*(μ:ℂ)*(c:ℂ)*Zy) (𝓝[>](0:ℝ)) (𝓝 Ey)∧
    Tendsto (fun u=>2*scaledBulkJx μ C u-ThermalAC.csMagnetization μ b*Zy) (𝓝[>](0:ℝ)) (𝓝 Jx)∧
    Tendsto (fun u=>2*scaledBulkJy μ C u+ThermalAC.csMagnetization μ b*Zx) (𝓝[>](0:ℝ)) (𝓝 Jy)∧
    Tendsto (fun u=>actualBYMomentumX a s Bx By Lx Ly u-ThermalAC.w μ*Bx-
      2*(μ:ℂ)*(c:ℂ)*(2*scaledBulkJx μ C u)-ThermalAC.csMagnetization μ b*Ey-
      2*ThermalAC.thermalMagnetization μ c b*Zy) (𝓝[>](0:ℝ)) (𝓝 Qx)∧
    Tendsto (fun u=>actualBYMomentumY a s Bx By Lx Ly u-ThermalAC.w μ*By-
      2*(μ:ℂ)*(c:ℂ)*(2*scaledBulkJy μ C u)+ThermalAC.csMagnetization μ b*Ex+
      2*ThermalAC.thermalMagnetization μ c b*Zx) (𝓝[>](0:ℝ)) (𝓝 Qy)

theorem actual_hot_thermal_transport_bulk {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    ActualHotThermalTransport a μ s c b Ex Ey Zx Zy
      (thermoJX ha.le hot μ c b Ex Ey Zx Zy s) (thermoJY ha.le hot μ c b Ex Ey Zx Zy s)
      (thermoQX ha.le hot μ c b Ex Ey Zx Zy s) (thermoQY ha.le hot μ c b Ex Ey Zx Zy s):=by
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,E,ex,ey,jx,jy,qx,qy⟩:=
    (actual_hot_thermal_physical_bulk ha hot μ0 ma S s0 angle b0 Ex Ey Zx Zy).fields
  exact ⟨Lx,Dx,Ly,Dy,X,Y,E,ex,ey,jx.sub_const _,jy.add_const _,
    (qx.sub_const _).sub_const _,(qy.add_const _).add_const _⟩

/-- The same true transport vector is attained at all nonzero
causal complex frequencies, and tends to the exact thermal
DC value along every such frequency approach. -/
theorem actual_hot_thermal_transport_DC_limit {a μ:ℝ} (ha:0<a) (hot:a<3)
    (μ0:0<μ) (ma:μ^2=a) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    Tendsto (thermoJX ha.le hot μ c b Ex Ey Zx Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (thermoJX ha.le hot μ c b Ex Ey Zx Zy 0))∧
    Tendsto (thermoJY ha.le hot μ c b Ex Ey Zx Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (thermoJY ha.le hot μ c b Ex Ey Zx Zy 0))∧
    Tendsto (thermoQX ha.le hot μ c b Ex Ey Zx Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (thermoQX ha.le hot μ c b Ex Ey Zx Zy 0))∧
    Tendsto (thermoQY ha.le hot μ c b Ex Ey Zx Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (thermoQY ha.le hot μ c b Ex Ey Zx Zy 0)):=by
  obtain ⟨X,Y,P,Q⟩:=hot_thermal_curves_closed ha hot μ angle b0 Ex Ey Zx Zy
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  exact ⟨(X 0 Z).tendsto.mono_left F,(Y 0 Z).tendsto.mono_left F,
    (P 0 Z).tendsto.mono_left F,(Q 0 Z).tendsto.mono_left F⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
