import AdS4CFT3.ThermalHairPolarDynamicConcreteGrowthSpectrum
import AdS4CFT3.ThermalHairPolarDynamicAllPositiveHarmonicBackground
import AdS4CFT3.ThermalHairPolarDynamicHighAngularCriticalCouplingLimit

/-!
# Actual high positive compact angular critical coupling

Construct every physically nondegenerate harmonic sector and
its actual analytic incoming family from one common finite-haired
branch, deriving the finite static response threshold at high
harmonic eigenvalues and its limit to minus infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

set_option maxHeartbeats 700000 in
/-- The large compact-harmonic static critical coupling is an actual
canonical source ratio, not an input to the background family. -/
theorem actual_concrete_high_angular_critical_coupling
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃(L:ℝ)(χ:ℝ→ℝ),0<L∧Tendsto χ atTop atBot∧
      ∀n>L,∀κ:ℝ,(∃!z:ℂ,0<z.re∧RealRobinMode (P.withHarmonic n) κ z)↔κ<χ n:=by
  classical
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  have force:=actual_smooth_horizon_force_limit (P:=P) T B
  obtain ⟨L,Lp,critical⟩:=actual_high_angular_finite_critical_Robin B T.lapse force bgQ 0
  have C (n:ℝ) (np:0<n):WeylBackground (P.withHarmonic n):=
    actual_weyl_background_all_positive_harmonics (P:=P) rfl T B np
  let A (n:ℝ) (np:0<n):AnalyticIncomingSource (P.withHarmonic n):=actual_global_analytic_physical_family T (C n np) clock field F
  have H (n:ℝ) (hn:L<n):∃x:ℝ,Tendsto (fun r:ℝ=>((A n (Lp.trans hn)).response (r:ℂ)).re)
      (𝓝[>](0:ℝ)) (𝓝 x)∧
      ∀κ:ℝ,(∃!z:ℂ,0<z.re∧RealRobinMode (P.withHarmonic n) κ z)↔κ<x:=by
    obtain ⟨x,_,G,H⟩:=critical n hn (C n (Lp.trans hn)) (A n (Lp.trans hn))
    exact ⟨x,G,H⟩
  let χ:=fun n:ℝ=>if hn:L<n then (H n hn).choose else 0
  refine ⟨L,χ,Lp,?_,?_⟩
  · apply actual_high_angular_critical_coupling_atBot B T.lapse force bgQ
    filter_upwards [eventually_gt_atTop L] with n hn
    refine ⟨C n (Lp.trans hn),A n (Lp.trans hn),?_⟩
    simpa only [χ,dif_pos hn] using (H n hn).choose_spec.1
  · intro n hn κ
    simpa only [χ,dif_pos hn] using (H n hn).choose_spec.2 κ

#print axioms actual_concrete_high_angular_critical_coupling
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
