import AdS4CFT3.HydroElectricRNDyonicThermalACNeutralOpen
/-! At purely magnetic angle, the exact neutral source Hall rows have the simple Green product 2μb(1+G) and its negative. This is the common algebra behind the hot neutral pole and its extremal removal. -/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability
namespace ThermalAC

lemma neutral_charge_drive_product (μ:ℝ) {b:ℝ} (B:b^2=1) {s G:ℂ}
    (G0:G≠0) (Zx Zy:ℂ):
    G*thermalDriveX μ 0 b s G Zx Zy=2*(μ:ℂ)*(b:ℂ)*(1+G)*Zy∧
    G*thermalDriveY μ 0 b s G Zx Zy= -2*(μ:ℂ)*(b:ℂ)*(1+G)*Zx:=by
  have A:(b:ℂ)^2=1:=by exact_mod_cast B
  unfold thermalDriveX thermalDriveY transportJX transportJY rawJX rawJY csMagnetization denom
  rw [A]
  norm_num
  constructor <;>field_simp [G0] <;>ring

theorem neutral_open_voltage_of_no_residue (μ:ℝ) {b:ℝ} (B:b^2=1) {s G Iq:ℂ}
    (s0:s≠0) (G0:G≠0) (Q:G+1= -s*Iq) (Zx Zy:ℂ):
    openE_X μ 0 b s G Zx Zy= -2*(μ:ℂ)*(b:ℂ)*Iq*Zy∧
    openE_Y μ 0 b s G Zx Zy=2*(μ:ℂ)*(b:ℂ)*Iq*Zx:=by
  obtain ⟨X,Y⟩:=neutral_open_exact μ B s0 G0 Zx Zy
  obtain ⟨J,K⟩:=neutral_charge_drive_product μ B (s:=s) G0 Zx Zy
  rw [J,add_comm (1:ℂ) G,Q] at X
  rw [K,add_comm (1:ℂ) G,Q] at Y
  apply And.intro <;>apply mul_left_cancel₀ s0
  · rw [X]
    ring
  · rw [Y]
    ring

end ThermalAC
end AdS4CFT3.Planar.Hydro.FiniteKStability
