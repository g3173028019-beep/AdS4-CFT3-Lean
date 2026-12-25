import AdS4CFT3.HydroElectricRNFiniteKExtremalNeutralThermalVoltage
import AdS4CFT3.HydroElectricRNFiniteKExtremalThermalTransportDC
/-! True common covariant neutral extremal open-circuit bulk with the exact zero-transport-charge sources. Voltage and its threshold are in the minimal radial module; this is the full physical UV dictionary link. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
theorem actual_ext_neutral_open_bulk {μ:ℝ} (μ0:0<μ) (ma:μ^2=3)
    {b:ℝ} (B:b^2=1) {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Zx Zy:ℂ):
    let E:=extNeutralOpenEX μ b Zx Zy s
    let F:=extNeutralOpenEY μ b Zx Zy s
    HomogeneousOptical.ActualHotThermalTransport 3 μ s 0 b E F Zx Zy 0 0
      (extThermalQX μ 0 b E F Zx Zy s) (extThermalQY μ 0 b E F Zx Zy s):=by
  let E:=extNeutralOpenEX μ b Zx Zy s
  let F:=extNeutralOpenEY μ b Zx Zy s
  have g:=ext_threshold_green_nonzero S s0
  obtain ⟨L,H⟩:=ThermalAC.neutral_electrical_exact B (s:=s) g
  have D:ThermalAC.electricalDet 0 b s (thresholdOpticalGreen s)≠0:=by
    unfold ThermalAC.electricalDet;rw [L,H];simp [s0,g]
  have A:(0:ℝ)^2+b^2=1:=by simpa using B
  have b0:b≠0:=by intro z;rw [z] at B;norm_num at B
  have T:=actual_extremal_normalized_thermal_transport μ0 ma S s0 A b0 E F Zx Zy
  have J:extThermalJX μ 0 b E F Zx Zy s=0∧extThermalJY μ 0 b E F Zx Zy s=0:=
    (ThermalAC.actual_open_circuit_unique μ 0 b D E F Zx Zy).mpr ⟨rfl,rfl⟩
  rw [J.1,J.2] at T
  exact T

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
