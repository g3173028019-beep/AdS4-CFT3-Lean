import AdS4CFT3.ThermalHairHomogeneousResponseAlgebra
import AdS4CFT3.ThermalHairHomogeneousPhysicalDeterminants

/-!
# Genuine homogeneous retarded scalar response on the half-plane and its physical edge

The actual selected regular advanced wave has strong BF coefficient
pair (alpha,beta), not assumed spectral response functions. Its
retarded Dirichlet scalar readout beta/alpha and real Robin scalar
readout alpha/(kappa alpha-beta) are meromorphic in the positive
Laplace half-plane. All off-axis growing frequencies and every
nonzero real Fourier frequency have nonvanishing denominators. At
the real-frequency axis these are the physical limiting-absorption
values; the exact imaginary current gives their spectral sign.

This statement does not include the independent homogeneous static
thermal charge, and does not rule out positive-real growing poles.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure ActualHomogeneousResponseFamily (P:PhysicalWeylProblem) (τ:ℝ→ℝ) where
  ψ : ℂ→ℝ→ℂ
  η : ℂ→ℝ→ℂ
  b : ℂ→ℝ→ℂ
  c : ℂ→ℝ→ℂ
  cH : ℂ→ℂ
  α : ℂ→ℂ
  β : ℂ→ℂ
  physical : ∀z∈closedLaplace,
    OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (ψ z) (η z)∧
    HomogeneousAdvancedTrace P.R P.s τ z (ψ z) (η z) (b z) (c z) P.R (cH z)∧
    HomogeneousBFTrace P.mu P.s (ψ z) (η z) (α z) (β z)
  continuity : ContinuousOn α closedLaplace∧ContinuousOn β closedLaplace
  analytic : ∀z∈openLaplace,AnalyticAt ℂ α z∧AnalyticAt ℂ β z
  no_nonreal_growth : ∀z∈closedLaplace,z.im≠0→α z≠0∧∀κ:ℝ,actualRobinSource κ α β z≠0
  physical_absorption : ∀z:ℂ,z.re=0→(conj (β z)*α z).im=z.im*P.R^2

theorem actual_homogeneous_retarded_response_family
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    Nonempty (ActualHomogeneousResponseFamily P τ):=by
  obtain ⟨ψ,η,b,c,cH,α,β,W,cont,ana⟩:=actual_homogeneous_closed_strong_BF_family B T clock
  refine ⟨⟨ψ,η,b,c,cH,α,β,W,cont,ana,?_,?_⟩⟩
  · intro z zp zi
    have Q:=W z zp
    obtain ⟨a,b,_⟩:=actual_homogeneous_true_axis_and_offaxis_determinants B T clock zp zi Q.1 Q.2.1 Q.2.2
    exact ⟨a,b⟩
  · intro z iz
    have zp:z∈closedLaplace:=by change 0≤z.re;rw [iz]
    have Q:=W z zp
    have rows:=actual_homogeneous_real_optical_rows B Q.1
    obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
    have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
      simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
        (tendsto_pi_nhds.mp B.exterior.uv) 1
    have eq:=homogeneous_ingoing_axis_BF_absorption B.mupos T.speed sl S rows Q.2.2 Q.2.1 iz
    simpa only [Complex.normSq_ofReal,pow_two] using eq

theorem ActualHomogeneousResponseFamily.response_law
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (F:ActualHomogeneousResponseFamily P τ)
    {z:ℂ} (iz:z.re=0) (zi:z.im≠0) (κ:ℝ):
    ContinuousWithinAt (actualDirichletResponse F.α F.β) closedLaplace z∧
    ContinuousWithinAt (actualRobinResponse κ F.α F.β) closedLaplace z∧
    (actualDirichletResponse F.α F.β z).im= -z.im*P.R^2/Complex.normSq (F.α z)∧
    (actualRobinResponse κ F.α F.β z).im= -z.im*P.R^2/
      Complex.normSq (actualRobinSource κ F.α F.β z):=by
  have zp:z∈closedLaplace:=by change 0≤z.re;rw [iz]
  obtain ⟨a,b⟩:=F.no_nonreal_growth z zp zi
  obtain ⟨c,d⟩:=actual_homogeneous_closed_response_continuity F.continuity.1 F.continuity.2 zp κ a (b κ)
  have eq:(conj (F.β z)*F.α z).im=z.im*Complex.normSq (P.R:ℂ):=by
    simpa only [Complex.normSq_ofReal,pow_two] using F.physical_absorption z iz
  refine ⟨c,d,?_,?_⟩
  · simpa only [actualDirichletResponse,Complex.normSq_ofReal,pow_two] using BF_absorption_normalized_response_sign a eq
  · simpa only [actualRobinResponse,actualRobinSource,Complex.normSq_ofReal,pow_two] using
      BF_absorption_robin_response_sign κ (b κ) eq

#print axioms actual_homogeneous_retarded_response_family
#print axioms ActualHomogeneousResponseFamily.response_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
