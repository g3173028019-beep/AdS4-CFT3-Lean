import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryPhysicalJets
import AdS4CFT3.ThermalHairHomogeneousPhysicalMetricInfinityFromUV

/-!
# Complete actual WeylBackground from genuine original geometry and BF endpoints

A true nonextremal physical Einstein–KG exterior
with the original constraint geometry, genuine
horizon jets, and physical compact UV rates provides
the full WeylBackground used in all current
homogeneous and polar spectral theorems. The
horizon force balance, angular nondegeneracy,
conserved-form flux background, smoothness and
original metric infinity are derived, not added
as circular hypotheses. This is the final abstract
nonlinear-background completion for the legacy
real family once its actual endpoint data are
identified.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_WeylBackground_from_geometry_UV
    {P:PhysicalWeylProblem} (gp:0<P.g) (lp:0<P.lam) (mp:0<P.mu)
    (G:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (U:PhysicalUVRates P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam))
    (gradientRate:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 3))
      atTop (𝓝 0)):
    WeylBackground P:=by
  obtain ⟨J,N,E⟩:=physical_jets_from_constraint_geometry gp lp G T
  obtain ⟨s0,Z0⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T G
  have tip:=geometry_horizon_KG_force_balance G T
  have MC:ContinuousOn P.M (Ioi P.R):=fun r hr=>(T.massCont r hr).continuousWithinAt
  have C:FiniteHairExterior P.R P.g P.lam (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam):=
    actual_exterior_compactification G T.radius gp lp T.lapse T.speed E MC T.lapseTipPos
      T.gravity T.lapseTip s0 Z0 T.scalarTip T.potentialTip T.massTip (by linarith [tip]) U
  exact ⟨J,G,G.smooth_rows,gp,lp,mp,C,fun r hr=>(T.lapse r hr).ne',N,
    actual_metricInfinity_from_UV_rates U,gradientRate⟩

theorem actual_WeylBackground_from_quartic_BF
    {P:PhysicalWeylProblem} (gp:0<P.g) (lp:0<P.lam) (mp:0<P.mu)
    (G:ConstraintGeometry P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) (realLift P.M) P.g)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {φ:ℝ→ℝ} {h α β:ℝ}
    (force:∀r>P.R,P.b r= -(9/4)*φ r+h*(φ r)^3)
    (mass:∀r>P.R,P.M r= -(9/4)+3*h*(φ r)^2)
    (X:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/P.mu)) atTop (𝓝 β))
    (N:Tendsto (scaledNormal φ P.p) atTop (𝓝 α))
    (D:Tendsto P.d atTop (𝓝 1))
    (S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1))
    (L:Tendsto (fun r=>ellR r (P.d r) (P.s r) (P.Z r) P.lam) atTop (𝓝 (P.lam+2))):
    WeylBackground P:=by
  have U:=actual_quartic_UV_rates G T.radius T.speed force mass mp X N D S L
  obtain ⟨V,Pr⟩:=strong_BF_amplitude_rates mp X N
  apply actual_WeylBackground_from_geometry_UV gp lp mp G T U
  apply Pr.congr'
  filter_upwards with r
  rfl

#print axioms actual_WeylBackground_from_geometry_UV
#print axioms actual_WeylBackground_from_quartic_BF
end AdS4CFT3.Scalar.Thermal.Homogeneous
