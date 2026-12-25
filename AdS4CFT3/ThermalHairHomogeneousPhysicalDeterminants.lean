import AdS4CFT3.ThermalHairHomogeneousStrongBFClosedLimit
import AdS4CFT3.ThermalHairHomogeneousAbsorption

/-! Actual axis and nonreal growing physical source denominator exclusion. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_homogeneous_true_axis_and_offaxis_determinants {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r)
    {z:ℂ} (zp:0≤z.re) (zi:z.im≠0) {ψ η b c:ℝ→ℂ} {cH α β:ℂ}
    (H:OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) ψ η)
    (A:HomogeneousAdvancedTrace P.R P.s τ z ψ η b c P.R cH)
    (F:HomogeneousBFTrace P.mu P.s ψ η α β):
    α≠0∧(∀κ:ℝ,(κ:ℂ)*α-β≠0)∧(z.re=0→(conj β*α).im=z.im*P.R^2):=by
  have rows:=actual_homogeneous_real_optical_rows B H
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have rn:(P.R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.radius.ne'
  rcases zp.eq_or_lt with eq|pos
  · have E:=homogeneous_ingoing_axis_BF_absorption B.mupos T.speed sl S rows F A eq.symm
    obtain ⟨n,k⟩:=BF_absorption_excludes_real_axis_source_zeros zi rn E
    refine ⟨n,k,fun _=>?_⟩
    simpa only [Complex.normSq_ofReal,pow_two] using E
  · have opt:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
    obtain ⟨n,k⟩:=homogeneous_offaxis_excludes_source_zeros B.mupos T.speed sl S opt rows F A pos zi rn
    exact ⟨n,k,fun e=>(pos.ne' e).elim⟩

#print axioms actual_homogeneous_true_axis_and_offaxis_determinants
end AdS4CFT3.Scalar.Thermal.Homogeneous
