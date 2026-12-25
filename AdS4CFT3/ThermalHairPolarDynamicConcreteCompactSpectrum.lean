import AdS4CFT3.ThermalHairPolarDynamicConcreteGrowthSpectrum
import AdS4CFT3.ThermalHairPolarDynamicAllPositiveHarmonicBackground
import AdS4CFT3.ThermalHairPolarDynamicCompactSpectrumFiniteCore

/-!
# A single true quartic finite-haired branch gives the full positive-λ compact growth spectrum

The physical radial functions and their actual endpoint regularity
are fixed once and for all. Every positive harmonic uses its true
nondegenerate gravity–matter chart, every growing frequency has the
true normalized two-column analytic physical incoming family, and
every Dirichlet and prescribed-real-Robin unstable root belongs to
a finite set of strictly positive real exponents with a uniform gap
from zero. The compact resolvent finite-sublevel spectrum is the
standard angular spectral input. The sign-changing low-harmonic
potential is not assumed positive; the statement allows its finite
set of actual growing modes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology

theorem actual_complete_compact_positive_harmonic_spectrum
    {ι:Type*} (K:CompactHarmonicSpectrum ι)
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let Pᵢ:=fun i=>P.withHarmonic (K.eigenvalue i)
    {q : ι × ℂ | 0<q.2.re∧¬DirichletFree (Pᵢ q.1) q.2}.Finite ∧
    {q : ι × ℂ | 0<q.2.re∧RealRobinMode (Pᵢ q.1) κ q.2}.Finite ∧
    ∃ε:ℝ,0<ε∧∀i z,0<z.re→‖z‖<ε→
      DirichletFree (Pᵢ i) z∧¬RealRobinMode (Pᵢ i) κ z :=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  let Pᵢ:=fun i=>P.withHarmonic (K.eigenvalue i)
  have C (i:ι):WeylBackground (Pᵢ i):=
    actual_weyl_background_all_positive_harmonics (P:=P) rfl T B (K.positive i)
  have qRate (i:ι):Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
    (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ (K.eigenvalue i) r 4)) atTop (𝓝 0):=bgQ
  have each(i:ι):{z:ℂ|0<z.re∧¬DirichletFree (Pᵢ i) z}.Finite:=
    (@actual_concrete_complete_growth_spectra R k d₀ p₀ p₁ l₀ B₀ U₀ g γ (K.eigenvalue i) μ
      d s Z φ p τ T (C i) clock field F κ (qRate i)).1
  have force:=actual_smooth_horizon_force_limit (P:=P) T B
  have DF:=finite_compact_dirichlet_from_single_harmonic_spectra K B C each T.lapse force bgQ
  have RF:=@actual_concrete_compact_growth_finite ι K R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ
    d s Z φ p τ T B C clock field F κ bgQ
  obtain ⟨ε,ep,H⟩:=compact_finite_spectra_positive_gap (G:=fun i z=>¬DirichletFree (Pᵢ i) z)
    (H:=fun i z=>RealRobinMode (Pᵢ i) κ z) DF RF
  refine ⟨DF,RF,ε,ep,?_⟩
  intro i z zp small
  have K:DirichletFree (Pᵢ i) z:=@Classical.byContradiction (DirichletFree (Pᵢ i) z) (H i z zp small).1
  exact ⟨K,(H i z zp small).2⟩

#print axioms actual_complete_compact_positive_harmonic_spectrum
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
