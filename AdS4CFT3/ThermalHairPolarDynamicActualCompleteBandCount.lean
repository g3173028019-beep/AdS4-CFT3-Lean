import AdS4CFT3.ThermalHairPolarDynamicConcreteGrowthSpectrum
import AdS4CFT3.ThermalHairPolarDynamicExactPhysicalBandCount

/-!
# Actual finite-hair growing-frequency count with visible and dark Dirichlet roots

The exact band-count theorem applies to genuinely constructed complete
finite spectral sets, not to arbitrary assumed finite enumerations.
For every positive harmonic and any prescribed real Robin coupling,
the actual canonical source is holomorphic in the growing half-plane,
its positive Dirichlet and Robin roots are all and only the physical
growth frequencies, and both finite root sets are constructed.
The true distinct-frequency count is the sum of the common dark roots
and the active free Weyl bands, including the static first band and
the unbounded final band.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window Frequency UVScale
open scoped Topology Classical

theorem actual_concrete_exact_growth_frequency_count
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun t=>quarticPrime g (φ t)) (fun t=>quarticHessian g (φ t)) γ l r 4)) atTop (𝓝 0)):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let A:=actual_global_analytic_physical_family T B clock field F
    ∃(D F:Finset ℝ),
      (∀r:ℝ,r∈D↔0<r∧¬DirichletFree P (r:ℂ))∧
      (∀r:ℝ,r∈F↔0<r∧RealRobinMode P κ (r:ℂ))∧
      F.card=(D.filter (fun r:ℝ=>A.scalarNumerator (r:ℂ)=0)).card+
        ((insert 0 D).filter (A.activeGrowthBand D κ)).card:=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  let A:=actual_global_analytic_physical_family T B clock field F
  have fin:=actual_physical_complete_positive_growth_spectra_finite T B A clock field F κ bgQ
  let D:=fin.1.toFinset
  let G:=fin.2.toFinset
  have dRead(r:ℝ):r∈D↔0<r∧A.dirichletDet (r:ℂ)=0:=fin.1.mem_toFinset
  have gRead(r:ℝ):r∈G↔0<r∧RealRobinMode P κ (r:ℂ):=fin.2.mem_toFinset
  refine ⟨D,G,?_,gRead,A.actual_exact_growth_frequency_count B D G κ dRead gRead⟩
  intro r
  rw [dRead]
  constructor
  · rintro ⟨rp,eq⟩
    exact ⟨rp,fun free=>((A.dirichlet_free_iff B (show 0<(r:ℂ).re from rp)).mp free) eq⟩
  · rintro ⟨rp,h⟩
    exact ⟨rp,not_ne_iff.mp (fun ne=>h ((A.dirichlet_free_iff B (show 0<(r:ℂ).re from rp)).mpr ne))⟩

#print axioms actual_concrete_exact_growth_frequency_count
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
