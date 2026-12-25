import AdS4CFT3.HydroElectricRNDyonicThermalACNeutralDriveProduct
/-!
# Neutral extremal open-circuit heat current is exactly the incoherent remainder

At a purely magnetic laboratory angle c=0, b²=1 and
the extremal Einstein--Maxwell charge μ²=3, the normalized
open-circuit voltages are ∓2μb Iq times the orthogonal
metric drives. The raw energy flux cancels identically
since w=4μ². After the genuine equilibrium magnetization
subtraction both heat rows are exactly 12 Iq times the
corresponding thermal source. This holds at every
nonzero physical frequency with G≠0.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

theorem neutral_extremal_open_heat_of_voltages {μ b:ℝ} (ma:μ^2=3) (B:b^2=1)
    {s G Iq:ℂ} (G0:G≠0) (Zx Zy:ℂ):
    let E:= -2*(μ:ℂ)*(b:ℂ)*Iq*Zy
    let F:=2*(μ:ℂ)*(b:ℂ)*Iq*Zx
    transportQX μ 0 b s G Iq E F Zx Zy=12*Iq*Zx∧
    transportQY μ 0 b s G Iq E F Zx Zy=12*Iq*Zy:=by
  have a:(μ:ℂ)^2=3:=by exact_mod_cast ma
  have b1:(b:ℂ)^2=1:=by exact_mod_cast B
  dsimp only
  unfold transportQX transportQY rawHeatX rawHeatY rawEnergyX rawEnergyY
    normElectric csMagnetization thermalMagnetization energyReg denom w
  rw [a,b1]
  norm_num
  constructor <;>field_simp [G0] <;>ring_nf <;>norm_num [a,b1] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
