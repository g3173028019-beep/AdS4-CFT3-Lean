import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalLabCalibration
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousBYActualUV
/-!
# Genuine homogeneous thermoelectric bulk and physical UV heat flux

For both electric and both thermal drives at any nonzero
closed-causal frequency, use the actual inverse of the
homogeneous Hodge source graph. The same exact covariant
Einstein–Maxwell radial field supplies electric currents
and the mixed Brown–York momenta. The stress index contact
−w B_i and chemical contact −2μc J_i give the actual
energy and heat UV fluxes. This links the regularized
thermal functions to a genuine common bulk solution.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat.Homogeneous DyonicBulk

structure ActualHotThermalProfile (a μ:ℝ) (s:ℂ) (c b:ℝ) (Ex Ey Zx Zy Jx Jy Qx Qy:ℂ):Prop where
  fields:∃Lx Dx Ly Dy:ℝ→ℂ,
    let Bx:=ThermalAC.metricSource s Zx
    let By:=ThermalAC.metricSource s Zy
    let C:=fun u=>rotate (c:ℂ) (-(b:ℂ)) (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy u)
    RegularEF a 0 0 s Lx Dx∧RegularEF a 0 0 s Ly Dy∧
    ActualHomogeneousDyonicClosed a s (c:ℂ) (-(b:ℂ)) Bx By Lx Dx Ly Dy∧
    Tendsto (fun u=>2*scaledBulkEx μ C u+2*(μ:ℂ)*(c:ℂ)*Zx) (𝓝[>](0:ℝ)) (𝓝 Ex)∧
    Tendsto (fun u=>2*scaledBulkEy μ C u+2*(μ:ℂ)*(c:ℂ)*Zy) (𝓝[>](0:ℝ)) (𝓝 Ey)∧
    Tendsto (fun u=>2*scaledBulkJx μ C u) (𝓝[>](0:ℝ)) (𝓝 Jx)∧
    Tendsto (fun u=>2*scaledBulkJy μ C u) (𝓝[>](0:ℝ)) (𝓝 Jy)∧
    Tendsto (fun u=>actualBYMomentumX a s Bx By Lx Ly u-ThermalAC.w μ*Bx-
      2*(μ:ℂ)*(c:ℂ)*(2*scaledBulkJx μ C u)) (𝓝[>](0:ℝ)) (𝓝 Qx)∧
    Tendsto (fun u=>actualBYMomentumY a s Bx By Lx Ly u-ThermalAC.w μ*By-
      2*(μ:ℂ)*(c:ℂ)*(2*scaledBulkJy μ C u)) (𝓝[>](0:ℝ)) (𝓝 Qy)

theorem actual_hot_thermal_physical_bulk {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    let G:=opticalGreen a ha.le hot s
    let Iq:=hotIncoherentCurve a ha.le hot s
    ActualHotThermalProfile a μ s c b Ex Ey Zx Zy
      (ThermalAC.rawJX μ c b s G Ex Ey Zx Zy) (ThermalAC.rawJY μ c b s G Ex Ey Zx Zy)
      (ThermalAC.rawHeatX μ c b s G Iq Ex Ey Zx Zy) (ThermalAC.rawHeatY μ c b s G Iq Ex Ey Zx Zy):=by
  let G:=opticalGreen a ha.le hot s
  let Iq:=hotIncoherentCurve a ha.le hot s
  let Bx:=ThermalAC.metricSource s Zx
  let By:=ThermalAC.metricSource s Zy
  obtain ⟨P,_,_,EX,EY,JX,JY,PX,PY⟩:=actual_hot_thermal_source_calibration ha hot μ0 ma S s0 angle b0 Ex Ey Zx Zy
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,X0,Y0,_,_,closed,UV,_,_⟩:=P.fields
  have ex:=(UV.ex.const_mul 2).add_const (2*(μ:ℂ)*(c:ℂ)*Zx)
  have ey:=(UV.ey.const_mul 2).add_const (2*(μ:ℂ)*(c:ℂ)*Zy)
  rw [EX] at ex
  rw [EY] at ey
  have jx:=UV.jx.const_mul 2
  have jy:=UV.jy.const_mul 2
  rw [JX] at jx
  rw [JY] at jy
  obtain ⟨u,v⟩:=actual_optical_vector_BY_UV ha.le hot.le X Y Bx By
  rw [X0] at u
  rw [Y0] at v
  have U:=u.sub_const (ThermalAC.w μ*Bx)
  have V:=v.sub_const (ThermalAC.w μ*By)
  rw [show -4*(((μ:ℂ)*ThermalAC.labX c b (G/(-s)) (-(μ:ℂ)) Bx By
    (ThermalAC.normElectric μ c Ex Zx) (ThermalAC.normElectric μ c Ey Zy))/(-s))-
    ThermalAC.w μ*Bx= -4*(μ:ℂ)*ThermalAC.labX c b (G/(-s)) (-(μ:ℂ)) Bx By
    (ThermalAC.normElectric μ c Ex Zx) (ThermalAC.normElectric μ c Ey Zy)/(-s)-ThermalAC.w μ*Bx by ring,PX] at U
  rw [show -4*(((μ:ℂ)*ThermalAC.labY c b (G/(-s)) (-(μ:ℂ)) Bx By
    (ThermalAC.normElectric μ c Ex Zx) (ThermalAC.normElectric μ c Ey Zy))/(-s))-
    ThermalAC.w μ*By= -4*(μ:ℂ)*ThermalAC.labY c b (G/(-s)) (-(μ:ℂ)) Bx By
    (ThermalAC.normElectric μ c Ex Zx) (ThermalAC.normElectric μ c Ey Zy)/(-s)-ThermalAC.w μ*By by ring,PY] at V
  have qx:=U.sub (jx.const_mul (2*(μ:ℂ)*(c:ℂ)))
  have qy:=V.sub (jy.const_mul (2*(μ:ℂ)*(c:ℂ)))
  exact ⟨Lx,Dx,Ly,Dy,X,Y,closed,ex,ey,jx,jy,qx,qy⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
