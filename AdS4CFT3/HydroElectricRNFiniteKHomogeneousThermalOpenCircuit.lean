import AdS4CFT3.HydroElectricRNDyonicThermalACOpenCircuit
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalTransportUV
/-!
# Actual nonzero-frequency open-circuit thermal bulk and zero-frequency voltages

At a finite magnetic angle the actual two-current electric
matrix is invertible throughout the nonzero closed causal
domain. The determinant is the swapped-angle denominator
over the original denominator, and both nonzero frequency
denominators are certified by genuine optical passivity.
A nonzero electric density makes the determinant remain
nonzero even at s=0. The actual open-circuit voltages are
therefore continuous and approach the standard Seebeck
values on every causal complex path.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalLab

def hotOpenEX {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_X μ c b s (opticalGreen a ha hot s) Zx Zy
def hotOpenEY {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_Y μ c b s (opticalGreen a ha hot s) Zx Zy
def hotOpenQX {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openQX μ c b s (opticalGreen a ha hot s) (hotIncoherentCurve a ha hot s) Zx Zy
def hotOpenQY {a:ℝ} (ha:0≤a) (hot:a<3) (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openQY μ c b s (opticalGreen a ha hot s) (hotIncoherentCurve a ha hot s) Zx Zy

lemma actual_thermal_denom_nonzero_dynamic {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    ThermalAC.denom c b s (opticalGreen a ha.le hot s)≠0:=by
  let G:=opticalGreen a ha.le hot s
  have p:=actual_optical_sigma_positive ha hot S s0
  have D:=ext_lab_den_nonzero p p angle
  have eq:labDen (opticalSigma a ha.le hot s) (opticalSigma a ha.le hot s) c b=
      ThermalAC.denom c b s G/s^2:=by
    rw [←thermalLabDen_eq]
    exact ThermalAC.lab_den_identity c b s0
  rw [eq] at D
  intro z
  exact D (by rw [z,zero_div])

theorem actual_hot_open_det_nonzero {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) {s:ℂ} (S:s∈closedRight) (s0:s≠0):
    ThermalAC.electricalDet c b s (opticalGreen a ha.le hot s)≠0:=by
  have sw:b^2+c^2=1:=by rwa [add_comm]
  have D:=actual_thermal_denom_nonzero_dynamic ha hot angle S s0
  have Q:=actual_thermal_denom_nonzero_dynamic ha hot sw S s0
  rw [ThermalAC.electrical_det_dual_angle angle D]
  exact div_ne_zero Q D

theorem actual_hot_open_det_closed_nonzero {a:ℝ} (ha:0<a) (hot:a<3) {c b:ℝ}
    (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0) {s:ℂ} (S:s∈closedRight):
    ThermalAC.electricalDet c b s (opticalGreen a ha.le hot s)≠0:=by
  by_cases z:s=0
  · subst s
    have sw:b^2+c^2=1:=by rwa [add_comm]
    have D:=actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
    have Q:=actual_hot_dyonic_homogeneous_no_pole ha hot sw c0 S
    rw [ThermalAC.electrical_det_dual_angle angle D]
    exact div_ne_zero Q D
  · exact actual_hot_open_det_nonzero ha hot angle S z

theorem actual_hot_open_circuit_bulk {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) {s:ℂ} (S:s∈closedRight) (s0:s≠0)
    (Zx Zy:ℂ):
    ActualHotThermalTransport a μ s c b
      (hotOpenEX ha.le hot μ c b Zx Zy s) (hotOpenEY ha.le hot μ c b Zx Zy s) Zx Zy
      0 0 (hotOpenQX ha.le hot μ c b Zx Zy s) (hotOpenQY ha.le hot μ c b Zx Zy s):=by
  let x:=hotOpenEX ha.le hot μ c b Zx Zy s
  let y:=hotOpenEY ha.le hot μ c b Zx Zy s
  have d:=actual_hot_open_det_nonzero ha hot angle S s0
  have E:thermoJX ha.le hot μ c b x y Zx Zy s=0∧thermoJY ha.le hot μ c b x y Zx Zy s=0:=
    (ThermalAC.actual_open_circuit_unique μ c b d x y Zx Zy).mpr ⟨rfl,rfl⟩
  have T:=actual_hot_thermal_transport_bulk ha hot μ0 ma S s0 angle b0 x y Zx Zy
  rw [E.1,E.2] at T
  exact T

theorem hot_open_voltages_closed {a:ℝ} (ha:0<a) (hot:a<3) (μ:ℝ) {c b:ℝ}
    (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0) (Zx Zy:ℂ):
    ContinuousOn (hotOpenEX ha.le hot μ c b Zx Zy) closedRight∧
    ContinuousOn (hotOpenEY ha.le hot μ c b Zx Zy) closedRight:=by
  let G:=opticalGreen a ha.le hot
  have g:ContinuousOn G closedRight:=(actual_optical_green_regular ha.le hot).1
  have S:ContinuousOn (fun s:ℂ=>s) closedRight:=continuousOn_id
  let D:=fun s=>ThermalAC.denom c b s (G s)
  have Dreg:ContinuousOn D closedRight:=((S.pow 2).const_mul ((c:ℂ)^2)).add ((g.pow 2).const_mul ((b:ℂ)^2))
  have dn:∀s∈closedRight,D s≠0:=fun s S=>actual_hot_dyonic_homogeneous_no_pole ha hot angle b0 S
  let L:=fun s=>ThermalAC.electricalL c b s (G s)
  let H:=fun s=>ThermalAC.electricalH c b s (G s)
  have l:ContinuousOn L closedRight:=(S.neg.mul g).div Dreg dn
  have h:ContinuousOn H closedRight:=(((S.pow 2).sub (g.pow 2)).const_mul ((c:ℂ)*(b:ℂ))).div Dreg dn
  let det:=fun s=>ThermalAC.electricalDet c b s (G s)
  have R:ContinuousOn det closedRight:=(l.pow 2).add (h.pow 2)
  have nz:∀s∈closedRight,det s≠0:=fun s S=>actual_hot_open_det_closed_nonzero ha hot angle c0 b0 S
  obtain ⟨X,Y,_,_⟩:=hot_thermal_curves_closed ha hot μ angle b0 0 0 Zx Zy
  exact ⟨((l.neg.mul X).add (h.mul Y)).div R nz,((h.neg.mul X).sub (l.mul Y)).div R nz⟩

theorem actual_hot_open_voltage_values {a μ:ℝ} (ha:0<a) (hot:a<3) (μ0:0<μ) (ma:μ^2=a)
    {c b:ℝ} (c0:c≠0) (b0:b≠0) (angle:c^2+b^2=1) (Zx Zy:ℂ):
    hotOpenEX ha.le hot μ c b Zx Zy 0= -ThermalAC.thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zx∧
    hotOpenEY ha.le hot μ c b Zx Zy 0= -ThermalAC.thermalWork μ/(2*(μ:ℂ)*(c:ℂ))*Zy:=by
  have G:=actual_optical_green_static ha.le hot
  rw [←thermalAC_gamma_matches ma] at G
  unfold hotOpenEX hotOpenEY
  rw [G]
  exact ThermalAC.dc_open_electric μ0.ne' c0 b0 angle Zx Zy

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
