import AdS4CFT3.HydroElectricRNDyonicThermalACOpenCircuit
/-!
# Exact arbitrary-angle thermal open voltage in common Maxwell units

Both physical thermoelectric source rows factor the same
G+1 after the local equilibrium magnetization subtraction.
Inverting the actual electric block then gives the exact
open voltage with the swapped Hodge denominator. This
not only recovers the hot Seebeck DC value but reveals
the distinct extremal O(s²) behavior at finite density
and the neutral O(s) behavior when the denominator loses
its nonzero DC value.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

theorem thermal_drive_factor {c b:ℝ} (angle:c^2+b^2=1) (μ:ℝ) {s G:ℂ}
    (D:denom c b s G≠0) (Zx Zy:ℂ):
    thermalDriveX μ c b s G Zx Zy=2*(μ:ℂ)*(G+1)*((c:ℂ)*s*Zx+(b:ℂ)*G*Zy)/denom c b s G∧
    thermalDriveY μ c b s G Zx Zy=2*(μ:ℂ)*(G+1)*((c:ℂ)*s*Zy-(b:ℂ)*G*Zx)/denom c b s G:=by
  have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold thermalDriveX thermalDriveY transportJX transportJY rawJX rawJY csMagnetization
  norm_num
  constructor
  · field_simp [D]
    unfold denom
    linear_combination (norm:=ring) (μ:ℂ)*(b:ℂ)*G^2*Zy*E
  · field_simp [D]
    unfold denom
    linear_combination (norm:=ring) -(μ:ℂ)*(b:ℂ)*G^2*Zx*E

lemma electric_inverse_drive_factors {c b:ℝ} (angle:c^2+b^2=1) {s G:ℂ}
    (D:denom c b s G≠0):
    -electricalL c b s G*(c:ℂ)*s-electricalH c b s G*(b:ℂ)*G=(c:ℂ)*G∧
    -electricalL c b s G*(b:ℂ)*G+electricalH c b s G*(c:ℂ)*s=(b:ℂ)*s:=by
  have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold electricalL electricalH
  constructor
  · field_simp [D]
    unfold denom
    linear_combination (norm:=ring) -(c:ℂ)*G*s^2*E
  · field_simp [D]
    unfold denom
    linear_combination (norm:=ring) -(b:ℂ)*s*G^2*E

theorem open_voltage_factor {c b:ℝ} (angle:c^2+b^2=1) (μ:ℝ) {s G:ℂ}
    (D:denom c b s G≠0) (DS:denom b c s G≠0) (Zx Zy:ℂ):
    openE_X μ c b s G Zx Zy=
      2*(μ:ℂ)*(G+1)*((c:ℂ)*G*Zx+(b:ℂ)*s*Zy)/denom b c s G∧
    openE_Y μ c b s G Zx Zy=
      2*(μ:ℂ)*(G+1)*((c:ℂ)*G*Zy-(b:ℂ)*s*Zx)/denom b c s G:=by
  let L:=electricalL c b s G
  let H:=electricalH c b s G
  let f:=2*(μ:ℂ)*(G+1)/denom c b s G
  have A:thermalDriveX μ c b s G Zx Zy=f*((c:ℂ)*s*Zx+(b:ℂ)*G*Zy):=by
    rw [(thermal_drive_factor angle μ D Zx Zy).1]
    unfold f
    ring
  have B:thermalDriveY μ c b s G Zx Zy=f*((c:ℂ)*s*Zy-(b:ℂ)*G*Zx):=by
    rw [(thermal_drive_factor angle μ D Zx Zy).2]
    unfold f
    ring
  obtain ⟨X,Y⟩:=electric_inverse_drive_factors angle D
  have X':-L*thermalDriveX μ c b s G Zx Zy+H*thermalDriveY μ c b s G Zx Zy=
      f*((c:ℂ)*G*Zx+(b:ℂ)*s*Zy):=by
    rw [A,B]
    change -L*(c:ℂ)*s-H*(b:ℂ)*G=(c:ℂ)*G at X
    change -L*(b:ℂ)*G+H*(c:ℂ)*s=(b:ℂ)*s at Y
    linear_combination (norm:=ring) f*Zx*X+f*Zy*Y
  have Y':-H*thermalDriveX μ c b s G Zx Zy-L*thermalDriveY μ c b s G Zx Zy=
      f*((c:ℂ)*G*Zy-(b:ℂ)*s*Zx):=by
    rw [A,B]
    change -L*(c:ℂ)*s-H*(b:ℂ)*G=(c:ℂ)*G at X
    change -L*(b:ℂ)*G+H*(c:ℂ)*s=(b:ℂ)*s at Y
    linear_combination (norm:=ring) f*Zy*X-f*Zx*Y
  unfold openE_X openE_Y
  change (-L*thermalDriveX μ c b s G Zx Zy+H*thermalDriveY μ c b s G Zx Zy)/electricalDet c b s G=_ ∧
    (-H*thermalDriveX μ c b s G Zx Zy-L*thermalDriveY μ c b s G Zx Zy)/electricalDet c b s G=_
  rw [X',Y',electrical_det_dual_angle angle D]
  unfold f
  constructor <;>field_simp [D,DS] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
