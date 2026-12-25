import AdS4CFT3.ThermalHairPolarDynamicDirichletOffaxisPhysical
import AdS4CFT3.ThermalHairPolarDynamicPositiveExteriorChart

/-!
# Physical Dirichlet spectral reality without an assumed chart sign

For a positive lapse and regular nonextremal horizon the original
Einstein enthalpy identity gives the positive chart denominators.
Consequently the physical coupled polar spectral-reality theorem
requires only the actual background equations and boundary data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex ComplexConjugate
open scoped Topology
variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ} {z:ℂ}
theorem physical_dirichlet_growth_is_real_from_background
    (G:Background R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w:ℝ→Cell} (W:OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam z w)
    (gp:0<γ) (lp:0<lam) (zr:0<z.re)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r)
    {D k p₀ b₀:ℝ} (Dp:0<D) (kp:0<k)
    (dz:Tendsto (realLift d) (𝓝[>]R) (𝓝 (D:ℂ))) (sz:Tendsto (realLift s) (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto (realLift Z) (𝓝[>]R) (𝓝 (k:ℂ))) (pz:Tendsto (realLift p) (𝓝[>]R) (𝓝 (p₀:ℂ)))
    (bz:Tendsto (realLift b) (𝓝[>]R) (𝓝 (b₀:ℂ)))
    {τ:ℝ→ℝ} (clock:Tendsto τ (𝓝[>]R) atBot)
    {a:ℝ→Advanced} {A:Advanced} (J:IngoingDataLimits R a A)
    (I:∀ᶠ r in 𝓝[>]R,w r=stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r))
    (U:MetricInfinity (realLift d) (realLift s) (realLift Z) (realLift p))
    {μ:ℝ} (mp:0<μ) {h j β:ℂ} 
    (MT:MetricTrace z w 0 h j) (BF:BFPacket (dynBFLog μ) dynBFWeight (realLift s) w 0 β)
    (force:Tendsto (fun r:ℝ=>(r:ℂ)*(b r:ℂ)) atTop (𝓝 0))
    (nontrivial:∃r>R,w r≠0):
    z.im=0:=by
  have gpjets:=reconstruct_positive_physical_jets G B dp sp kp lp gp sz Zz
  have ep:=actual_positive_exterior_ell G dp kp lp sz Zz
  exact physical_dirichlet_growth_is_real gpjets B S W gp lp zr dp sp ep Dp kp dz sz Zz pz bz clock J I U mp MT BF force nontrivial

#print axioms physical_dirichlet_growth_is_real_from_background
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
