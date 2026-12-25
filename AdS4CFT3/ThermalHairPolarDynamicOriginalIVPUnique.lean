import AdS4CFT3.ThermalHairPolarDynamicOriginalVelocityCLM
import AdS4CFT3.ThermalHairPolarDynamicLinearIVPUnique

/-! Actual original radial IVP uniqueness, using physical continuous coefficients and the linear evolution criterion. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

theorem actual_original_mode_IVP_unique {R g l:ℝ} {d s Z p b M:ℝ→ℝ}
    (H:FiniteHairExterior R g l (physicalCoordinates d s Z p b M g l)) {z:ℂ} (zn:z≠0)
    {u v:ℝ→Cell}
    (U:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z u)
    (V:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) g l z v)
    {r₀:ℝ} (hr:R<r₀) (eq:u r₀=v r₀):
    ∀r>R,u r=v r:=by
  let L:=fun r:ℝ=>physicalVelocityCLM r (d r) (s r) (Z r) (p r) (b r) (M r) g l z
  have C:=physical_velocity_operator_continuous H zn
  have J(w:ℝ→Cell) (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b)
      (realLift M) g l z w)(r:ℝ)(h:R<r):HasDerivAt w (L r (w r)) r:=by
    change HasDerivAt w (physicalVelocityCLM r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r
    rw [physicalVelocityCLM_apply]
    apply hasDerivAt_pi.mpr
    intro i
    exact W.wave r h i
  exact continuous_linear_ODE_unique_on_exterior C (J u U) (J v V) hr eq

#print axioms actual_original_mode_IVP_unique
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
