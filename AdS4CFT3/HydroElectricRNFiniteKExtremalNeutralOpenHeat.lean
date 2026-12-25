import AdS4CFT3.HydroElectricRNDyonicThermalACNeutralExtremalHeat
import AdS4CFT3.HydroElectricRNFiniteKExtremalNeutralThermalOpen
import AdS4CFT3.HydroElectricRNFiniteKExtremalOpticalThresholdReactive
/-!
# Actual neutral extremal open-circuit heat and reactive voltage

The same actual zero-charge-current bulk has exact heat
response 12 Iq_ext ζ. Its closed-causal DC is zero and both
voltage and heat have a genuine first-frequency reactive
coefficient proportional to the positive static partner
ratio. The normalized Luttinger metric force is meaningful
at extremality without interpreting it as finite ∇T/T.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def extNeutralOpenQX (μ b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  extThermalQX μ 0 b (extNeutralOpenEX μ b Zx Zy s) (extNeutralOpenEY μ b Zx Zy s) Zx Zy s
def extNeutralOpenQY (μ b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  extThermalQY μ 0 b (extNeutralOpenEX μ b Zx Zy s) (extNeutralOpenEY μ b Zx Zy s) Zx Zy s

theorem actual_ext_neutral_open_heat_exact {μ b:ℝ} (ma:μ^2=3) (B:b^2=1)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Zx Zy:ℂ):
    extNeutralOpenQX μ b Zx Zy s=12*thresholdOpticalIncoherent s*Zx∧
    extNeutralOpenQY μ b Zx Zy s=12*thresholdOpticalIncoherent s*Zy:=by
  obtain ⟨X,Y⟩:=actual_ext_neutral_open_exact μ B S s0 Zx Zy
  unfold extNeutralOpenQX extNeutralOpenQY extThermalQX extThermalQY
  rw [X,Y]
  exact ThermalAC.neutral_extremal_open_heat_of_voltages ma B (ext_threshold_green_nonzero S s0) Zx Zy

def extremalReactive:ℂ:=thresholdUVField 1 0/(thresholdUVField 1 0+thresholdUVSlope 1 0)

lemma actual_ext_incoherent_first_jet:
    Tendsto (fun s=>thresholdOpticalIncoherent s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 extremalReactive):=by
  apply actual_threshold_subleading_optical.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have s0:s≠0:=by simpa using S.2
  have P:=actual_threshold_incoherent_exact S.1
  have E:thresholdOpticalSigma s-1/s=thresholdOpticalIncoherent s:=by
    unfold thresholdOpticalSigma
    field_simp [s0]
    linear_combination (norm:=ring) -P
  exact congrArg (fun v=>v/s) E

theorem actual_ext_neutral_open_heat_DC {μ b:ℝ} (ma:μ^2=3) (B:b^2=1) (Zx Zy:ℂ):
    Tendsto (extNeutralOpenQX μ b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0)∧
    Tendsto (extNeutralOpenQY μ b Zx Zy) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by
  have Q:=((actual_threshold_incoherent_closed 0 (by simp [closedRight])).tendsto).mono_left
    (nhdsWithin_mono _ (inter_subset_left:closedRight∩({0}ᶜ:Set ℂ)⊆closedRight))
  rw [actual_threshold_incoherent_zero] at Q
  have X: Tendsto (fun s=>12*thresholdOpticalIncoherent s*Zx)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by simpa only [mul_zero,zero_mul] using (Q.const_mul 12).mul_const Zx
  have Y: Tendsto (fun s=>12*thresholdOpticalIncoherent s*Zy)
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=by simpa only [mul_zero,zero_mul] using (Q.const_mul 12).mul_const Zy
  constructor
  · apply X.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_neutral_open_heat_exact ma B S.1 (by simpa using S.2) Zx Zy).1.symm
  · apply Y.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    exact (actual_ext_neutral_open_heat_exact ma B S.1 (by simpa using S.2) Zx Zy).2.symm

theorem actual_ext_neutral_open_reactive_voltage (μ:ℝ) {b:ℝ} (B:b^2=1) (Zx Zy:ℂ):
    Tendsto (fun s=>extNeutralOpenEX μ b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (-2*(μ:ℂ)*(b:ℂ)*extremalReactive*Zy))∧
    Tendsto (fun s=>extNeutralOpenEY μ b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (2*(μ:ℂ)*(b:ℂ)*extremalReactive*Zx)):=by
  have X:=((actual_ext_incoherent_first_jet.const_mul (-2*(μ:ℂ)*(b:ℂ))).mul_const Zy)
  have Y:=((actual_ext_incoherent_first_jet.const_mul (2*(μ:ℂ)*(b:ℂ))).mul_const Zx)
  constructor
  · apply X.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have E:extNeutralOpenEX μ b Zx Zy s= -2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zy:=
      (actual_ext_neutral_open_exact μ B S.1 (by simpa using S.2) Zx Zy).1
    change -2*(μ:ℂ)*(b:ℂ)*(thresholdOpticalIncoherent s/s)*Zy=extNeutralOpenEX μ b Zx Zy s/s
    rw [E]
    ring
  · apply Y.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have E:extNeutralOpenEY μ b Zx Zy s=2*(μ:ℂ)*(b:ℂ)*thresholdOpticalIncoherent s*Zx:=
      (actual_ext_neutral_open_exact μ B S.1 (by simpa using S.2) Zx Zy).2
    change 2*(μ:ℂ)*(b:ℂ)*(thresholdOpticalIncoherent s/s)*Zx=extNeutralOpenEY μ b Zx Zy s/s
    rw [E]
    ring

theorem actual_ext_neutral_open_reactive_heat {μ b:ℝ} (ma:μ^2=3) (B:b^2=1) (Zx Zy:ℂ):
    Tendsto (fun s=>extNeutralOpenQX μ b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (12*extremalReactive*Zx))∧
    Tendsto (fun s=>extNeutralOpenQY μ b Zx Zy s/s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (12*extremalReactive*Zy)):=by
  have X:=((actual_ext_incoherent_first_jet.const_mul 12).mul_const Zx)
  have Y:=((actual_ext_incoherent_first_jet.const_mul 12).mul_const Zy)
  constructor
  · apply X.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have E:extNeutralOpenQX μ b Zx Zy s=12*thresholdOpticalIncoherent s*Zx:=
      (actual_ext_neutral_open_heat_exact ma B S.1 (by simpa using S.2) Zx Zy).1
    change 12*(thresholdOpticalIncoherent s/s)*Zx=extNeutralOpenQX μ b Zx Zy s/s
    rw [E]
    ring
  · apply Y.congr'
    filter_upwards [self_mem_nhdsWithin] with s S
    have E:extNeutralOpenQY μ b Zx Zy s=12*thresholdOpticalIncoherent s*Zy:=
      (actual_ext_neutral_open_heat_exact ma B S.1 (by simpa using S.2) Zx Zy).2
    change 12*(thresholdOpticalIncoherent s/s)*Zy=extNeutralOpenQY μ b Zx Zy s/s
    rw [E]
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
