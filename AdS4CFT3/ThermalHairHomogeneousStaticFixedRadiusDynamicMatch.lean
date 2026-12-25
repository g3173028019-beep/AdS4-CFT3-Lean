import AdS4CFT3.ThermalHairHomogeneousActualStaticBoundaryMatrix

/-!
# Exact fixed-radius static column versus the constrained dynamical continuation

The independently constructed static matrix has a unit
scalar, zero thermal charge column. The actual selected
Jost field at z=0 satisfies the same genuine static
regular field equation with zero source and has exactly
unit horizon amplitude. Completeness thus identifies the
two scalar columns on the exterior, and their true BF
coefficients coincide. The thermal column is not obtained
by this continuation; it remains the independent J=1
inhomogeneous solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_static_selected_zero_charge
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    ActualStaticForcedSolution P 1 0 (A.scalar 0):=by
  have zp:0≤(0:ℂ).re:=by simp
  obtain ⟨seed,M⟩:=Jost.selected_spec A.background (1:ℂ) zp
  have F:ForcedStaticDifferential P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
      (actualStaticThermalLoad P 0) (Jost.principal P.s) (A.h 0):=by
    refine ⟨M.field,?_⟩
    intro r hr
    simpa [Jost.load,actualStaticThermalLoad,ActualHomogeneousJostData.h] using M.kg r hr
  have H:=A.actual_static_regular_forced_field_complete B T seed.continuous seed.horizon F.field
    (actual_static_forced_master_readout B 0 F) (seed.regular_derivative A.background zp)
  have E:A.scalar 0=A.h 0:=by
    funext r
    simp [ActualHomogeneousJostData.scalar,Jost.staticField,Jost.clockFactor]
  rwa [E]

theorem StaticBoundaryMatrix.actual_fixed_radius_selected_BF
    {P:PhysicalWeylProblem} (M:StaticBoundaryMatrix P) {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    M.αa=A.α 0∧M.βa=A.β 0:=by
  have zp:(0:ℂ)∈closedLaplace:=by change 0≤(0:ℂ).re; simp
  have H:=A.actual_static_selected_zero_charge B T
  have E:=M.actual_BF_unique A B T H (A.physical_BF B T zp)
  unfold StaticBoundaryMatrix.alpha StaticBoundaryMatrix.beta at E
  simp only [one_mul,zero_mul,add_zero] at E
  exact ⟨E.1.symm,E.2.symm⟩

theorem StaticBoundaryMatrix.actual_fixed_radius_selected_source
    {P:PhysicalWeylProblem} (M:StaticBoundaryMatrix P) {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    M.robinScalar κ=(κ:ℂ)*A.α 0-A.β 0:=by
  obtain ⟨h,q⟩:=M.actual_fixed_radius_selected_BF A B T
  unfold StaticBoundaryMatrix.robinScalar
  rw [h,q]

#print axioms ActualHomogeneousJostData.actual_static_selected_zero_charge
#print axioms StaticBoundaryMatrix.actual_fixed_radius_selected_source
end AdS4CFT3.Scalar.Thermal.Homogeneous
