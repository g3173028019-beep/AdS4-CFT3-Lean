import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalPhysicalBulk
/-!
# Common actual heat-flux calibration for hot or extremal EF source graphs

An actual homogeneous covariant optical/Hodge graph plus
the exact algebraic source and current identifications
determines the raw heat profile through the genuine
quasilocal EF momentum. The proof only needs a physical
0≤a≤3 exterior, not a simple-zero horizon. This common
interface makes the extremal normalized Luttinger metric
source comparison possible without a new bulk ansatz.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open DyonicBulk

theorem actual_thermal_profile_of_calibrated_graph {a μ:ℝ} (ha:0≤a) (h3:a≤3)
    {s:ℂ} {c b:ℝ} {σ x y ex ey jx jy Ex Ey Zx Zy G Iq:ℂ}
    (P:ActualHomogeneousLabOptical a μ s c b σ
      (ThermalAC.metricSource s Zx) (ThermalAC.metricSource s Zy) x y ex ey jx jy)
    (EX:2*ex+2*(μ:ℂ)*(c:ℂ)*Zx=Ex)
    (EY:2*ey+2*(μ:ℂ)*(c:ℂ)*Zy=Ey)
    (JX:2*jx=ThermalAC.rawJX μ c b s G Ex Ey Zx Zy)
    (JY:2*jy=ThermalAC.rawJY μ c b s G Ex Ey Zx Zy)
    (PX:-4*(μ:ℂ)*x/(-s)-ThermalAC.w μ*ThermalAC.metricSource s Zx=
      ThermalAC.rawEnergyX μ c b s G Iq Ex Ey Zx Zy)
    (PY:-4*(μ:ℂ)*y/(-s)-ThermalAC.w μ*ThermalAC.metricSource s Zy=
      ThermalAC.rawEnergyY μ c b s G Iq Ex Ey Zx Zy):
    ActualHotThermalProfile a μ s c b Ex Ey Zx Zy
      (ThermalAC.rawJX μ c b s G Ex Ey Zx Zy) (ThermalAC.rawJY μ c b s G Ex Ey Zx Zy)
      (ThermalAC.rawHeatX μ c b s G Iq Ex Ey Zx Zy) (ThermalAC.rawHeatY μ c b s G Iq Ex Ey Zx Zy):=by
  let Bx:=ThermalAC.metricSource s Zx
  let By:=ThermalAC.metricSource s Zy
  obtain ⟨Lx,Dx,Ly,Dy,X,Y,X0,Y0,_,_,closed,UV,_,_⟩:=P.fields
  have ex' := (UV.ex.const_mul 2).add_const (2*(μ:ℂ)*(c:ℂ)*Zx)
  have ey' := (UV.ey.const_mul 2).add_const (2*(μ:ℂ)*(c:ℂ)*Zy)
  rw [EX] at ex'
  rw [EY] at ey'
  have jx':=UV.jx.const_mul 2
  have jy':=UV.jy.const_mul 2
  rw [JX] at jx'
  rw [JY] at jy'
  obtain ⟨u,v⟩:=actual_optical_vector_BY_UV ha h3 X Y Bx By
  rw [X0] at u
  rw [Y0] at v
  have U:=u.sub_const (ThermalAC.w μ*Bx)
  have V:=v.sub_const (ThermalAC.w μ*By)
  have A:-4*((μ:ℂ)*x/(-s))-ThermalAC.w μ*Bx=ThermalAC.rawEnergyX μ c b s G Iq Ex Ey Zx Zy:=by
    calc
      _= -4*(μ:ℂ)*x/(-s)-ThermalAC.w μ*Bx:=by ring
      _=_:=PX
  have B:-4*((μ:ℂ)*y/(-s))-ThermalAC.w μ*By=ThermalAC.rawEnergyY μ c b s G Iq Ex Ey Zx Zy:=by
    calc
      _= -4*(μ:ℂ)*y/(-s)-ThermalAC.w μ*By:=by ring
      _=_:=PY
  rw [A] at U
  rw [B] at V
  exact ⟨Lx,Dx,Ly,Dy,X,Y,closed,ex',ey',jx',jy',
    U.sub (jx'.const_mul (2*(μ:ℂ)*(c:ℂ))),V.sub (jy'.const_mul (2*(μ:ℂ)*(c:ℂ)))⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
