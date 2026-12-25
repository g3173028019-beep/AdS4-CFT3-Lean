import AdS4CFT3.ThermalHairHomogeneousCompletePhysicalSourceSpectrum
import AdS4CFT3.ThermalHairHomogeneousActualFiniteGrowthSpectrum

/-!
# Entire physical homogeneous source-free growing spectrum

Combining actual regular-advanced one-dimensional solution
space, unique strong BF source pair, and the actual finite
selected growth spectrum yields the physically complete
regular-advanced homogeneous scalar spectrum. Both Dirichlet
and arbitrary fixed real Robin growth frequencies are real
positive, finite and separated from zero, with a finite upper
bound. This theorem concerns the original regular-advanced
master class, including every nonzero such mode, with no
extra global family assumption. Static thermodynamic charge
J!=0 remains a separate sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def physicalHomogeneousDirichletGrowth (P:PhysicalWeylProblem) (τ:ℝ→ℝ):Set ℂ:=
  {z∈openLaplace|actualRegularHomogeneousDirichletMode P τ z}

def physicalHomogeneousRobinGrowth (P:PhysicalWeylProblem) (τ:ℝ→ℝ) (κ:ℝ):Set ℂ:=
  {z∈openLaplace|actualRegularHomogeneousRobinMode P τ κ z}

theorem ActualHomogeneousJostData.complete_physical_growth_source_sets
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    physicalHomogeneousDirichletGrowth P τ=homogeneousDirichletGrowth J.α∧
      physicalHomogeneousRobinGrowth P τ κ=homogeneousRobinGrowth κ J.α J.β:=by
  constructor
  · ext z
    constructor
    · intro h
      exact ⟨h.1,(J.actual_regular_Dirichlet_mode_iff B T (show z∈closedLaplace from (show 0<z.re from h.1).le)).mp h.2⟩
    · intro h
      exact ⟨h.1,(J.actual_regular_Dirichlet_mode_iff B T (show z∈closedLaplace from (show 0<z.re from h.1).le)).mpr h.2⟩
  · ext z
    constructor
    · intro h
      exact ⟨h.1,(J.actual_regular_Robin_mode_iff B T (show z∈closedLaplace from (show 0<z.re from h.1).le) κ).mp h.2⟩
    · intro h
      exact ⟨h.1,(J.actual_regular_Robin_mode_iff B T (show z∈closedLaplace from (show 0<z.re from h.1).le) κ).mpr h.2⟩

theorem actual_complete_physical_homogeneous_growth_spectra
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r)
    (κ:ℝ):
    (physicalHomogeneousDirichletGrowth P τ).Finite∧(physicalHomogeneousRobinGrowth P τ κ).Finite∧
      ∃e b:ℝ,0<e∧0<b∧∀z∈(physicalHomogeneousDirichletGrowth P τ)∪(physicalHomogeneousRobinGrowth P τ κ),
        z.im=0∧e≤z.re∧z.re<b:=by
  obtain ⟨J,jk⟩:=actual_homogeneous_concrete_Jost_data B T clock
  have T':HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M:=by rw [jk];exact T
  obtain ⟨D,R⟩:=J.complete_physical_growth_source_sets B T' κ
  rw [D,R]
  exact J.actual_complete_finite_growth_spectra B T' κ

#print axioms actual_complete_physical_homogeneous_growth_spectra
end AdS4CFT3.Scalar.Thermal.Homogeneous
