import AdS4CFT3.HydroElectricRNDyonicThermalACNeutralDriveProduct
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdIncoherent
/-! True neutral extremal open voltage. The dynamical 1/s pole is removed exactly by G+1=−s Iq_ext, and vanishing true radial incoherent coefficient forces the measured open voltage to zero. -/
noncomputable section
set_option maxHeartbeats 220000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
namespace ExtremalAxial

def extNeutralOpenEX (μ b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_X μ 0 b s (thresholdOpticalGreen s) Zx Zy
def extNeutralOpenEY (μ b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_Y μ 0 b s (thresholdOpticalGreen s) Zx Zy

lemma ext_threshold_green_nonzero {s:ℂ} (S:s∈closedRight) (s0:s≠0):thresholdOpticalGreen s≠0:=by
  intro z
  have p:=actual_threshold_optical_sigma_positive S s0
  unfold thresholdOpticalSigma at p
  rw [z,zero_div,zero_re] at p
  exact p.false

theorem actual_ext_neutral_open_exact (μ:ℝ) {b:ℝ} (B:b^2=1) {s:ℂ}
    (S:s∈closedRight) (s0:s≠0) (Zx Zy:ℂ):
    extNeutralOpenEX μ b Zx Zy s= -2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zy∧
    extNeutralOpenEY μ b Zx Zy s=2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zx:=
  ThermalAC.neutral_open_voltage_of_no_residue μ B s0 (ext_threshold_green_nonzero S s0)
    (actual_threshold_incoherent_exact S) Zx Zy

theorem actual_ext_neutral_open_voltage_limits (μ:ℝ) {b:ℝ} (B:b^2=1) (Zx Zy:ℂ):
    Tendsto (extNeutralOpenEX μ b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0)∧
    Tendsto (extNeutralOpenEY μ b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
  have S:(0:ℂ)∈closedRight:=by simp [closedRight]
  have Z:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have Q:=((actual_threshold_incoherent_closed 0 S).tendsto).mono_left Z
  rw [actual_threshold_incoherent_zero] at Q
  have X: Tendsto (fun s=> -2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
    simpa using (Q.const_mul (-2*(μ:ℂ)*(b:ℂ))).mul_const Zy
  have Y: Tendsto (fun s=> 2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zx)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
    simpa using (Q.const_mul (2*(μ:ℂ)*(b:ℂ))).mul_const Zx
  constructor
  · apply X.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_neutral_open_exact μ B S.1 (by simpa using S.2) Zx Zy).1.symm
  · apply Y.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_neutral_open_exact μ B S.1 (by simpa using S.2) Zx Zy).2.symm

end ExtremalAxial
end AdS4CFT3.Planar.Hydro.FiniteKStability
