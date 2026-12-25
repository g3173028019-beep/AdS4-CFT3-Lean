import AdS4CFT3.HydroElectricRNDyonicThermalACOpenVoltageFactor
import AdS4CFT3.HydroElectricRNFiniteKExtremalNeutralOpenHeat
/-!
# Actual extremal open circuit at nonzero charge and magnetic density

For c,b≠0 the original and swapped physical denominators
remain nonzero on the full closed causal frequency domain.
The true zero-current bulk therefore has a nonsingular
extremal open voltage. Its first nonzero term is quadratic
in s, with exact coefficient 2μρ_ext ζ_i/c, in contrast
to the neutral extremal voltage linear in s. The metric
drive is the normalized Luttinger force at zero T.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open HomogeneousOptical

def extOpenEX (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_X μ c b s (thresholdOpticalGreen s) Zx Zy
def extOpenEY (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openE_Y μ c b s (thresholdOpticalGreen s) Zx Zy
def extOpenQX (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openQX μ c b s (thresholdOpticalGreen s) (thresholdOpticalIncoherent s) Zx Zy
def extOpenQY (μ c b:ℝ) (Zx Zy:ℂ) (s:ℂ):ℂ:=
  ThermalAC.openQY μ c b s (thresholdOpticalGreen s) (thresholdOpticalIncoherent s) Zx Zy

lemma actual_ext_open_det_nonzero {c b:ℝ} (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0)
    {s:ℂ} (S:s∈closedRight):ThermalAC.electricalDet c b s (thresholdOpticalGreen s)≠0:=by
  have A:b^2+c^2=1:=by rwa [add_comm]
  have D:=ext_threshold_den_nonzero angle b0 S
  have DS:=ext_threshold_den_nonzero A c0 S
  rw [ThermalAC.electrical_det_dual_angle angle D]
  exact div_ne_zero DS D

theorem actual_ext_charged_open_bulk {μ:ℝ} (μ0:0<μ) (ma:μ^2=3)
    {c b:ℝ} (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0)
    {s:ℂ} (S:s∈closedRight) (s0:s≠0) (Zx Zy:ℂ):
    ActualHotThermalTransport 3 μ s c b
      (extOpenEX μ c b Zx Zy s) (extOpenEY μ c b Zx Zy s) Zx Zy
      0 0 (extOpenQX μ c b Zx Zy s) (extOpenQY μ c b Zx Zy s):=by
  let E:=extOpenEX μ c b Zx Zy s
  let F:=extOpenEY μ c b Zx Zy s
  have J:extThermalJX μ c b E F Zx Zy s=0∧extThermalJY μ c b E F Zx Zy s=0:=
    (ThermalAC.actual_open_circuit_unique μ c b (actual_ext_open_det_nonzero angle c0 b0 S) E F Zx Zy).mpr ⟨rfl,rfl⟩
  have T:=actual_extremal_normalized_thermal_transport μ0 ma S s0 angle b0 E F Zx Zy
  rw [J.1,J.2] at T
  exact T

theorem actual_ext_open_voltage_factor {c b:ℝ} (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0)
    (μ:ℝ) {s:ℂ} (S:s∈closedRight) (Zx Zy:ℂ):
    extOpenEX μ c b Zx Zy s=
      -2*(μ:ℂ)*s*thresholdOpticalIncoherent s*
        ((c:ℂ)*thresholdOpticalGreen s*Zx+(b:ℂ)*s*Zy)/ThermalAC.denom b c s (thresholdOpticalGreen s)∧
    extOpenEY μ c b Zx Zy s=
      -2*(μ:ℂ)*s*thresholdOpticalIncoherent s*
        ((c:ℂ)*thresholdOpticalGreen s*Zy-(b:ℂ)*s*Zx)/ThermalAC.denom b c s (thresholdOpticalGreen s):=by
  have A:b^2+c^2=1:=by rwa [add_comm]
  obtain ⟨X,Y⟩:=ThermalAC.open_voltage_factor angle μ (ext_threshold_den_nonzero angle b0 S)
    (ext_threshold_den_nonzero A c0 S) Zx Zy
  rw [actual_threshold_incoherent_exact S] at X Y
  unfold extOpenEX extOpenEY
  constructor <;>first | (rw [X];ring) | (rw [Y];ring)

lemma ext_swapped_den_tendsto (c b:ℝ):
    Tendsto (fun s=>ThermalAC.denom b c s (thresholdOpticalGreen s))
      (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 ((c:ℂ)^2)):=by
  have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
  have F:𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0≤𝓝[closedRight] 0:=nhdsWithin_mono _ inter_subset_left
  have G: Tendsto thresholdOpticalGreen (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 (-1)):=
    by simpa only [threshold_green_zero] using (actual_threshold_optical_Green_regular.2 0 Z).tendsto.mono_left F
  have P:Tendsto (fun s:ℂ=>s) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0) (𝓝 0):=nhdsWithin_le_nhds
  have T:=((P.pow 2).const_mul ((b:ℂ)^2)).add ((G.pow 2).const_mul ((c:ℂ)^2))
  simpa only [ThermalAC.denom,zero_pow (by norm_num:2≠0),mul_zero,zero_add,neg_sq,one_pow,mul_one] using T

theorem actual_ext_charged_open_voltage_second_jet {c b:ℝ} (angle:c^2+b^2=1) (c0:c≠0) (b0:b≠0)
    (μ:ℝ) (Zx Zy:ℂ):
    Tendsto (fun s=>extOpenEX μ c b Zx Zy s/s^2) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (2*(μ:ℂ)*extremalReactive/(c:ℂ)*Zx))∧
    Tendsto (fun s=>extOpenEY μ c b Zx Zy s/s^2) (𝓝[closedRight∩({0}ᶜ:Set ℂ)] 0)
      (𝓝 (2*(μ:ℂ)*extremalReactive/(c:ℂ)*Zy)):=by
  let L:=𝓝[closedRight∩({0}ᶜ:Set ℂ)] (0:ℂ)
  let ρ:=extremalReactive
  have G:Tendsto thresholdOpticalGreen L (𝓝 (-1)):=by
    have Z:(0:ℂ)∈closedRight:=by simp [closedRight]
    simpa only [threshold_green_zero] using (actual_threshold_optical_Green_regular.2 0 Z).tendsto.mono_left
      (nhdsWithin_mono _ (inter_subset_left:closedRight∩({0}ᶜ:Set ℂ)⊆closedRight))
  have S:Tendsto (fun s:ℂ=>s) L (𝓝 0):=nhdsWithin_le_nhds
  have F:=actual_ext_incoherent_first_jet.const_mul (-2*(μ:ℂ))
  have D:=ext_swapped_den_tendsto c b
  have cn:(c:ℂ)≠0:=ofReal_ne_zero.mpr c0
  have X: Tendsto (fun s=>(c:ℂ)*thresholdOpticalGreen s*Zx+(b:ℂ)*s*Zy) L
      (𝓝 ((c:ℂ)*(-1)*Zx+(b:ℂ)*0*Zy)):=
    ((G.const_mul (c:ℂ)).mul_const Zx).add ((S.const_mul (b:ℂ)).mul_const Zy)
  have Y: Tendsto (fun s=>(c:ℂ)*thresholdOpticalGreen s*Zy-(b:ℂ)*s*Zx) L
      (𝓝 ((c:ℂ)*(-1)*Zy-(b:ℂ)*0*Zx)):=
    ((G.const_mul (c:ℂ)).mul_const Zy).sub ((S.const_mul (b:ℂ)).mul_const Zx)
  have TX: Tendsto (fun s=>-2*(μ:ℂ)*(thresholdOpticalIncoherent s/s)*
      ((c:ℂ)*thresholdOpticalGreen s*Zx+(b:ℂ)*s*Zy)/ThermalAC.denom b c s (thresholdOpticalGreen s)) L
      (𝓝 ((-2*(μ:ℂ)*ρ)*((c:ℂ)*(-1)*Zx+(b:ℂ)*0*Zy)/((c:ℂ)^2))):=
    (F.mul X).div D (pow_ne_zero 2 cn)
  have TY: Tendsto (fun s=>-2*(μ:ℂ)*(thresholdOpticalIncoherent s/s)*
      ((c:ℂ)*thresholdOpticalGreen s*Zy-(b:ℂ)*s*Zx)/ThermalAC.denom b c s (thresholdOpticalGreen s)) L
      (𝓝 ((-2*(μ:ℂ)*ρ)*((c:ℂ)*(-1)*Zy-(b:ℂ)*0*Zx)/((c:ℂ)^2))):=
    (F.mul Y).div D (pow_ne_zero 2 cn)
  have Ex:(-2*(μ:ℂ)*ρ)*((c:ℂ)*(-1)*Zx+(b:ℂ)*0*Zy)/((c:ℂ)^2)=2*(μ:ℂ)*ρ/(c:ℂ)*Zx:=by field_simp [cn] <;>ring
  have Ey:(-2*(μ:ℂ)*ρ)*((c:ℂ)*(-1)*Zy-(b:ℂ)*0*Zx)/((c:ℂ)^2)=2*(μ:ℂ)*ρ/(c:ℂ)*Zy:=by field_simp [cn] <;>ring
  rw [Ex] at TX
  rw [Ey] at TY
  constructor
  · apply TX.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    have s0:s≠0:=by simpa using X.2
    rw [(actual_ext_open_voltage_factor angle c0 b0 μ X.1 Zx Zy).1]
    have A:b^2+c^2=1:=by rwa [add_comm]
    field_simp [s0,ext_threshold_den_nonzero A c0 X.1] <;>ring
  · apply TY.congr'
    filter_upwards [self_mem_nhdsWithin] with s X
    have s0:s≠0:=by simpa using X.2
    rw [(actual_ext_open_voltage_factor angle c0 b0 μ X.1 Zx Zy).2]
    have A:b^2+c^2=1:=by rwa [add_comm]
    field_simp [s0,ext_threshold_den_nonzero A c0 X.1] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
