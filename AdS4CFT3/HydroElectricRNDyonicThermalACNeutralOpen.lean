import AdS4CFT3.HydroElectricRNDyonicThermalACOpenCircuit
/-!
# Neutral magnetic open circuit: genuine voltage-pole algebra

At c=0 the laboratory electric density vanishes while the
magnetic background is nonzero. For every nonzero frequency
the open-circuit voltage is well-defined; its electric block
is l=−s/G and h=0. Thus the measured open voltage carries an
explicit 1/s factor. This is the dynamical counterpart of
the stationary neutral zero-current thermal obstruction.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

lemma neutral_electrical_exact {b:ℝ} (B:b^2=1) {s G:ℂ} (G0:G≠0):
    electricalL 0 b s G= -s/G∧electricalH 0 b s G=0:=by
  have A:(b:ℂ)^2=1:=by exact_mod_cast B
  unfold electricalL electricalH denom
  rw [A]
  constructor
  · norm_num <;>field_simp [G0] <;>ring
  · simp

theorem neutral_open_exact (μ:ℝ) {b:ℝ} (B:b^2=1) {s G:ℂ} (s0:s≠0) (G0:G≠0) (Zx Zy:ℂ):
    s*openE_X μ 0 b s G Zx Zy=G*thermalDriveX μ 0 b s G Zx Zy∧
    s*openE_Y μ 0 b s G Zx Zy=G*thermalDriveY μ 0 b s G Zx Zy:=by
  obtain ⟨L,H⟩:=neutral_electrical_exact B (s:=s) G0
  unfold openE_X openE_Y electricalDet
  rw [L,H]
  constructor <;>field_simp [G0,s0] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
