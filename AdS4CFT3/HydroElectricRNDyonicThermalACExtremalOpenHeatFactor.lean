import AdS4CFT3.HydroElectricRNDyonicThermalACOpenVoltageFactor
/-!
# Exact all-angle extremal open-circuit heat matrix

When w=4μ²=12, exact charge cancellation removes the chemical
and thermal-magnetization contact pair, leaving quasilocal
energy plus the magnetic electric-source contact. The same
swapped-angle denominator then gives the full regularized
open heat current in terms of the true optical incoherent
remainder. Its small-s first coefficient is universal across
finite-density magnetic angles, with an exactly decoupled
neutral special case.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

lemma open_heat_contact {μ c b:ℝ} {s G Iq Ex Ey Zx Zy:ℂ}
    (J:transportJX μ c b s G Ex Ey Zx Zy=0∧transportJY μ c b s G Ex Ey Zx Zy=0):
    transportQX μ c b s G Iq Ex Ey Zx Zy=rawEnergyX μ c b s G Iq Ex Ey Zx Zy+2*(μ:ℂ)*(b:ℂ)*Ey∧
    transportQY μ c b s G Iq Ex Ey Zx Zy=rawEnergyY μ c b s G Iq Ex Ey Zx Zy-2*(μ:ℂ)*(b:ℂ)*Ex:=by
  obtain ⟨X,Y⟩:=J
  unfold transportJX at X
  unfold transportJY at Y
  unfold transportQX transportQY rawHeatX rawHeatY thermalMagnetization
  rw [sub_eq_zero.mp X,show rawJY μ c b s G Ex Ey Zx Zy= -(csMagnetization μ b*Zx) from eq_neg_of_add_eq_zero_left Y]
  unfold csMagnetization
  constructor <;>ring

lemma extremal_raw_energy_factor {μ:ℝ} (ma:μ^2=3) (c b:ℝ) (s G Iq Ex Ey Zx Zy:ℂ):
    rawEnergyX μ c b s G Iq Ex Ey Zx Zy=
      (2*(μ:ℂ)*((c:ℂ)*s*Ex+(b:ℂ)*G*Ey)-4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)*Zy-
        4*(μ:ℂ)^2*(b:ℂ)^2*G*Iq*Zx)/denom c b s G∧
    rawEnergyY μ c b s G Iq Ex Ey Zx Zy=
      (2*(μ:ℂ)*(-(b:ℂ)*G*Ex+(c:ℂ)*s*Ey)+4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)*Zx-
        4*(μ:ℂ)^2*(b:ℂ)^2*G*Iq*Zy)/denom c b s G:=by
  have a:(μ:ℂ)^2=3:=by exact_mod_cast ma
  have W:w μ=4*(μ:ℂ)^2:=by unfold w;rw [a];norm_num
  unfold rawEnergyX rawEnergyY energyReg normElectric
  rw [W]
  constructor <;>ring

lemma swapped_den_sum (c b:ℝ) (s G:ℂ) (angle:c^2+b^2=1):
    s^2+G^2-denom b c s G-denom c b s G=0:=by
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold denom
  linear_combination (norm:=ring) -(s^2+G^2)*A

lemma swapped_den_factor (c b:ℝ) (s G:ℂ) (angle:c^2+b^2=1):
    ((c:ℂ)^2-(b:ℂ)^2)*s^2+(b:ℂ)^2*denom b c s G-(c:ℂ)^2*denom c b s G=0:=by
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold denom
  linear_combination (norm:=ring) ((b:ℂ)^2-(c:ℂ)^2)*s^2*A

theorem actual_extremal_open_heat_factor {μ c b:ℝ} (ma:μ^2=3) (angle:c^2+b^2=1)
    {s G Iq:ℂ} (D:denom c b s G≠0) (DS:denom b c s G≠0) (Q:G+1= -s*Iq) (Zx Zy:ℂ):
    openQX μ c b s G Iq Zx Zy=
      (4*(μ:ℂ)^2*Iq*((b:ℂ)^2*s^2-(c:ℂ)^2*G)*Zx+
        4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)^2*Zy)/denom b c s G∧
    openQY μ c b s G Iq Zx Zy=
      (4*(μ:ℂ)^2*Iq*((b:ℂ)^2*s^2-(c:ℂ)^2*G)*Zy-
        4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)^2*Zx)/denom b c s G:=by
  let E:=openE_X μ c b s G Zx Zy
  let F:=openE_Y μ c b s G Zx Zy
  have det:electricalDet c b s G≠0:=by rw [electrical_det_dual_angle angle D];exact div_ne_zero DS D
  have J:= (actual_open_circuit_unique μ c b det E F Zx Zy).mpr ⟨rfl,rfl⟩
  obtain ⟨X,Y⟩:=open_heat_contact (Iq:=Iq) J
  obtain ⟨U,V⟩:=extremal_raw_energy_factor ma c b s G Iq E F Zx Zy
  obtain ⟨EE,FF⟩:=open_voltage_factor angle μ D DS Zx Zy
  change E=_ at EE
  change F=_ at FF
  change transportQX μ c b s G Iq E F Zx Zy=_ ∧
    transportQY μ c b s G Iq E F Zx Zy=_
  rw [X,Y,U,V,EE,FF]
  have A:=swapped_den_sum c b s G angle
  have B:=swapped_den_factor c b s G angle
  constructor
  · field_simp [D,DS]
    linear_combination (norm:=ring) 4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)*Zy*A+
      4*(μ:ℂ)^2*s*(((c:ℂ)^2-(b:ℂ)^2)*G-(b:ℂ)^2*denom c b s G)*Zx*Q-
      4*(μ:ℂ)^2*Iq*G*Zx*B
  · field_simp [D,DS]
    linear_combination (norm:=ring) -4*(μ:ℂ)^2*(c:ℂ)*(b:ℂ)*(G+1)*Zx*A+
      4*(μ:ℂ)^2*s*(((c:ℂ)^2-(b:ℂ)^2)*G-(b:ℂ)^2*denom c b s G)*Zy*Q-
      4*(μ:ℂ)^2*Iq*G*Zy*B

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
