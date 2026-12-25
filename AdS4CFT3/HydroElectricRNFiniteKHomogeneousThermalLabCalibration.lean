import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotDyonicLabCalibration
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousHotOpticalIncoherent
import AdS4CFT3.HydroElectricRNDyonicThermalACRegularizedGraph
/-!
# Common physical thermal-source and electric Hodge dictionary

The previous true arbitrary-source homogeneous magnetic bulk
uses Maxwell amplitudes in common normalized units. Restore
the standard Einstein–Maxwell convention by doubling the
normalized electric field and current; background chemical
potential at the lab angle is 2μc. The thermal force is
ζ=−s B and physical electric source is E=2e+2μc ζ.
This theorem identifies the *same* true source inversion with
the algebraically regularized thermoelectric response.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

lemma thermalLabDen_eq (c b:ℝ) (σ:ℂ):
    ThermalAC.labDen c b σ=ExtremalLab.labDen σ σ c b:=by
  unfold ThermalAC.labDen ExtremalLab.labDen
  ring
lemma thermalLabHall_eq (c b:ℝ) (σ:ℂ):
    ThermalAC.labHall c b σ=ExtremalLab.labHall σ σ c b:=by
  unfold ThermalAC.labHall ExtremalLab.labHall
  rw [thermalLabDen_eq]
  ring
lemma thermalLabOrigX_eq (c b:ℝ) (σ V Bx By ex ey:ℂ):
    ThermalAC.labX c b σ V Bx By ex ey=dualMetricOrigX σ σ V V c b Bx By ex ey:=by
  unfold ThermalAC.labX dualMetricOrigX metricOrigX
  rw [thermalLabDen_eq]
lemma thermalLabOrigY_eq (c b:ℝ) (σ V Bx By ex ey:ℂ):
    ThermalAC.labY c b σ V Bx By ex ey=dualMetricOrigY σ σ V V c b Bx By ex ey:=by
  unfold ThermalAC.labY dualMetricOrigY metricOrigY
  rw [thermalLabDen_eq]

lemma thermalLabCurrentX_eq (c b:ℝ) (σ V Bx By ex ey:ℂ):
    ThermalAC.measuredJX c b σ V Bx By ex ey=
    σ/labDen σ σ c b*ex+labHall σ σ c b*ey+(c:ℂ)*V/labDen σ σ c b*Bx-(b:ℂ)*σ*V/labDen σ σ c b*By:=by
  unfold ThermalAC.measuredJX
  rw [thermalLabDen_eq,thermalLabHall_eq]
lemma thermalLabCurrentY_eq (c b:ℝ) (σ V Bx By ex ey:ℂ):
    ThermalAC.measuredJY c b σ V Bx By ex ey=
    σ/labDen σ σ c b*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/labDen σ σ c b*Bx+(c:ℂ)*V/labDen σ σ c b*By:=by
  unfold ThermalAC.measuredJY
  rw [thermalLabDen_eq,thermalLabHall_eq]

lemma thermalAC_gamma_matches {μ a:ℝ} (ma:μ^2=a):
    ThermalAC.γ μ=(HomogeneousStatic.gamma a:ℂ):=by
  have E:(μ:ℂ)^2=(a:ℂ):=by exact_mod_cast ma
  unfold ThermalAC.γ ThermalAC.w HomogeneousStatic.gamma
  rw [E]
  push_cast
  rfl

theorem actual_hot_thermal_source_calibration {a μ:ℝ} (ha:0<a) (hot:a<3)
    (μ0:0<μ) (ma:μ^2=a) {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (Ex Ey Zx Zy:ℂ):
    let G:=opticalGreen a ha.le hot s
    let Iq:=hotIncoherentCurve a ha.le hot s
    let σ:=G/(-s)
    let V:=-(μ:ℂ)
    let Bx:=ThermalAC.metricSource s Zx
    let By:=ThermalAC.metricSource s Zy
    let ex:=ThermalAC.normElectric μ c Ex Zx
    let ey:=ThermalAC.normElectric μ c Ey Zy
    let x:=ThermalAC.labX c b σ V Bx By ex ey
    let y:=ThermalAC.labY c b σ V Bx By ex ey
    let jx:=ThermalAC.measuredJX c b σ V Bx By ex ey
    let jy:=ThermalAC.measuredJY c b σ V Bx By ex ey
    ActualHomogeneousLabOptical a μ s c b σ Bx By x y ex ey jx jy∧
    -s*Bx=Zx∧ -s*By=Zy∧ 2*ex+2*(μ:ℂ)*(c:ℂ)*Zx=Ex∧2*ey+2*(μ:ℂ)*(c:ℂ)*Zy=Ey∧
    2*jx=ThermalAC.rawJX μ c b s G Ex Ey Zx Zy∧
    2*jy=ThermalAC.rawJY μ c b s G Ex Ey Zx Zy∧
    -4*(μ:ℂ)*x/(-s)-ThermalAC.w μ*Bx=ThermalAC.rawEnergyX μ c b s G Iq Ex Ey Zx Zy∧
    -4*(μ:ℂ)*y/(-s)-ThermalAC.w μ*By=ThermalAC.rawEnergyY μ c b s G Iq Ex Ey Zx Zy:=by
  let G:=opticalGreen a ha.le hot s
  let Iq:=hotIncoherentCurve a ha.le hot s
  let σ:=G/(-s)
  let V:=-(μ:ℂ)
  let Bx:=ThermalAC.metricSource s Zx
  let By:=ThermalAC.metricSource s Zy
  let ex:=ThermalAC.normElectric μ c Ex Zx
  let ey:=ThermalAC.normElectric μ c Ey Zy
  have P:=genuine_hot_homogeneous_lab_sigma ha hot μ0 ma S s0 angle Bx By ex ey
  have D:ThermalAC.denom c b s G≠0:=actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
  have Q:G+ThermalAC.γ μ= -s*Iq:=by rw [thermalAC_gamma_matches ma];exact actual_hot_incoherent_exact ha.le hot S
  obtain ⟨J,K⟩:=ThermalAC.exact_measured_charge_regularized μ c b s0 D Ex Ey Zx Zy
  obtain ⟨X,Y⟩:=ThermalAC.exact_measured_energy_regularized μ c b s0 D Q Ex Ey Zx Zy
  refine ⟨?_,?_,?_,?_,?_,J,K,X,Y⟩
  · rw [thermalLabOrigX_eq,thermalLabOrigY_eq,thermalLabCurrentX_eq,thermalLabCurrentY_eq]
    exact P
  · unfold ThermalAC.metricSource;field_simp [s0]
  · unfold ThermalAC.metricSource;field_simp [s0]
  · unfold ThermalAC.normElectric;ring
  · unfold ThermalAC.normElectric;ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
