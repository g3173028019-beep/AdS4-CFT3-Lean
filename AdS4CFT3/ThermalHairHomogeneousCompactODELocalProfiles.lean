import AdS4CFT3.ThermalHairHomogeneousCompactMetricLocalProfiles

/-! # The true nonlinear compact derivative profiles are constructed

The original quartic compact mass slope, lapse slope,
true physical KG momentum and its compact derivative are
explicit products of the actual scalar, scalar normal,
mass, χ and metric profiles. Therefore only their genuine
local Banach first parameter jets are needed as inputs.
The on-shell derivative profiles of mass, lapse and
momentum no longer need to be separately prescribed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace CompactLocalRealReadout
variable {t u:ℝ} {R:ℝ→ℝ} {m χ φ gφ:ℝ→ℝ→ℝ}

theorem actual_mass_slope (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t) (γ h:ℝ)
    (M:CompactLocalRealReadout t u m) (V:CompactLocalRealReadout t u φ) (G:CompactLocalRealReadout t u gφ):
    CompactLocalRealReadout t u (compactOriginalMassSlope γ h R m φ gφ):=by
  have r:=actual_radius U D
  have F:=actual_blackening U D Rp M
  have J:=actual_jacobian U D Rp
  have I:=actual_inverse_jacobian U D
  have P:=quartic_potential U h V
  let kinetic:=((F.mul ((G.mul J).pow 2)).mul (const U (1/2)))
  apply ((((const U γ).mul (r.pow 2)).mul (kinetic.add P)).mul I).congr
  exact Eventually.of_forall fun _ _ _=>by unfold compactOriginalMassSlope;ring

theorem actual_lapse_slope (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t) (γ:ℝ) (G:CompactLocalRealReadout t u gφ):
    CompactLocalRealReadout t u (compactOriginalLapseSlope γ R gφ):=by
  have r:=actual_radius U D
  have J:=actual_jacobian U D Rp
  have I:=actual_inverse_jacobian U D
  apply ((((const U γ).mul r).neg.mul ((G.mul J).pow 2)).mul I).congr
  exact Eventually.of_forall fun _ _ _=>rfl

theorem actual_momentum (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (Rp:0<R t)
    (M:CompactLocalRealReadout t u m) (X:CompactLocalRealReadout t u χ)
    (G:CompactLocalRealReadout t u gφ):
    CompactLocalRealReadout t u (compactOriginalMomentum R m χ gφ):=by
  have r:=actual_radius U D
  have F:=actual_blackening U D Rp M
  have J:=actual_jacobian U D Rp
  exact (((X.neg.exp.mul (r.pow 2)).mul F).mul (G.mul J))

theorem actual_momentum_slope (U:u∈Ioo (0:ℝ) 1)
    (D:DifferentiableAt ℝ R t) (h:ℝ)
    (X:CompactLocalRealReadout t u χ) (V:CompactLocalRealReadout t u φ):
    CompactLocalRealReadout t u (compactOriginalMomentumSlope h R χ φ):=by
  have r:=actual_radius U D
  have I:=actual_inverse_jacobian U D
  exact (((X.neg.exp.mul (r.pow 2)).mul (quartic_force U h V)).mul I)

end CompactLocalRealReadout

#print axioms CompactLocalRealReadout.actual_mass_slope
#print axioms CompactLocalRealReadout.actual_lapse_slope
#print axioms CompactLocalRealReadout.actual_momentum
#print axioms CompactLocalRealReadout.actual_momentum_slope
end AdS4CFT3.Scalar.Thermal.Homogeneous
