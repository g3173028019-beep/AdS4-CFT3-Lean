import AdS4CFT3.HydroElectricRNFiniteKPolarEFPhysicalParity
/-!
# Symmetry and parity of the direct EF Einstein tensor

The metric readout is polar: all perturbations odd under
y→−y vanish. This holds at the level of the directly contracted
covariant residual. The reflected entries of the symmetric
rank-two Einstein tensor agree, so the seven nonzero candidates
suffice to close every coordinate component.
-/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
open EFCovariant

theorem efEinstein_cross_y (b:Background) (s k:ℂ) (e d dd:EFComponents):
    let r:=efEinsteinResidual b s k e d dd
    r 0 3=0∧r 1 3=0∧r 2 3=0∧r 3 0=0∧r 3 1=0∧r 3 2=0:=by
  dsimp only
  have P:=efEinsteinResidual_parity b s k e d dd
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply EFCovariant.Par2.cross_y_zero P
  all_goals decide

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
