import AdS4CFT3.HydroElectricRNFiniteKHomogeneousThermalProfileGeneralization
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdIncoherent
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicThresholdAdmittance
/-!
# Actual extremal finite-frequency heat-current graph

The source ζ is the normalized gravitational Luttinger
metric force ζ=−s B, well-defined as a linear source
even on the zero-temperature background. It is not a
claim about imposing a finite ratio ∇T/T at T=0.

The same threshold Darboux physical optical response
supplies the arbitrary two electric and two metric drives.
Its exact vanishing pole-subtracted DC extension is the
single input to the same true heat-current dictionary.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open HomogeneousOptical ExtremalLab

lemma extremal_thermal_gamma {μ:ℝ} (ma:μ^2=3):ThermalAC.γ μ=1:=by
  rw [thermalAC_gamma_matches ma]
  norm_num [HomogeneousStatic.gamma]

theorem actual_extremal_thermal_bulk {μ:ℝ} (μ0:0<μ) (ma:μ^2=3)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    (Ex Ey Zx Zy:ℂ):
    let G:=thresholdOpticalGreen s
    let Iq:=thresholdOpticalIncoherent s
    ActualHotThermalProfile 3 μ s c b Ex Ey Zx Zy
      (ThermalAC.rawJX μ c b s G Ex Ey Zx Zy) (ThermalAC.rawJY μ c b s G Ex Ey Zx Zy)
      (ThermalAC.rawHeatX μ c b s G Iq Ex Ey Zx Zy) (ThermalAC.rawHeatY μ c b s G Iq Ex Ey Zx Zy):=by
  let G:=thresholdOpticalGreen s
  let Iq:=thresholdOpticalIncoherent s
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
  have P:=actual_extremal_threshold_lab_graph μ0 ma S s0 angle Bx By ex ey
  have A:ActualHomogeneousLabOptical 3 μ s c b σ Bx By x y ex ey jx jy:=by
    unfold x y jx jy
    rw [thermalLabOrigX_eq,thermalLabOrigY_eq,thermalLabCurrentX_eq,thermalLabCurrentY_eq]
    exact P
  have D:ThermalAC.denom c b s G≠0:=ext_threshold_den_nonzero angle b0 S
  have Q:G+ThermalAC.γ μ= -s*Iq:=by
    rw [extremal_thermal_gamma ma]
    exact actual_threshold_incoherent_exact S
  obtain ⟨J,K⟩:=ThermalAC.exact_measured_charge_regularized μ c b s0 D Ex Ey Zx Zy
  obtain ⟨X,Y⟩:=ThermalAC.exact_measured_energy_regularized μ c b s0 D Q Ex Ey Zx Zy
  apply actual_thermal_profile_of_calibrated_graph (by norm_num) le_rfl A
    _ _ J K X Y
  · unfold ex ThermalAC.normElectric
    ring
  · unfold ey ThermalAC.normElectric
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
