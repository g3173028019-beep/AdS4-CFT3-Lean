import AdS4CFT3.ThermalHairHomogeneousBFZeroTerminal
import AdS4CFT3.ThermalHairHomogeneousActualSimpleDirichlet
import AdS4CFT3.ThermalHairHomogeneousActualPoleSides

/-!
# All genuine homogeneous source roots are bright and simple

The exact BF terminal uniqueness theorem rules out a common vanishing
of both scalar asymptotic coefficients for the nonzero normalized
physical master. Therefore every Dirichlet root has a nonzero
numerator, every real Robin root has nonzero Dirichlet coefficient,
and each positive growth root is a simple pole with the corresponding
genuine source. The genuine mode spaces remain one-dimensional.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_Dirichlet_Robin_source_disjoint
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) (κ:ℝ):
    ¬(J.α z=0 ∧ actualRobinSource κ J.α J.β z=0):=by
  intro ⟨a,r⟩
  exact J.actual_no_common_BF_source_zero B T zp ⟨a,by
    unfold actualRobinSource at r
    rw [a,mul_zero,zero_sub,neg_eq_zero] at r
    exact r⟩

theorem ActualHomogeneousJostData.all_actual_positive_Dirichlet_roots_simple
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n) (root:J.α (n:ℂ)=0):
    deriv J.α (n:ℂ)≠0:=by
  have bn:J.β (n:ℂ)≠0:=fun e=>J.actual_no_common_BF_source_zero B T np.le ⟨root,e⟩
  exact J.actual_simple_Dirichlet_growth_root B T np bn root

theorem ActualHomogeneousJostData.all_actual_positive_Robin_roots_simple
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n κ:ℝ} (np:0<n) (root:actualRobinSource κ J.α J.β (n:ℂ)=0):
    deriv (actualRobinSource κ J.α J.β) (n:ℂ)≠0:=by
  have an:J.α (n:ℂ)≠0:=fun e=>J.actual_Dirichlet_Robin_source_disjoint B T np.le κ ⟨e,root⟩
  exact J.actual_simple_Robin_growth_root B T np an root

theorem ActualHomogeneousJostData.all_actual_Dirichlet_roots_visible
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a:ℝ} (ap:0<a) (root:J.α (a:ℂ)=0):
    ∃g:ℂ→ℂ,AnalyticAt ℂ g (a:ℂ)∧0<(g (a:ℂ)).re∧(g (a:ℂ)).im=0∧
      (∀ᶠ z in 𝓝[≠](a:ℂ),actualDirichletResponse J.α J.β z=g z/(z-(a:ℂ)))∧
      Tendsto (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (𝓝[>]a) atTop∧
      Tendsto (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (𝓝[<]a) atBot:=
  J.actual_visible_Dirichlet_pole B T ap root
    (fun e=>J.actual_no_common_BF_source_zero B T ap.le ⟨root,e⟩)

#print axioms ActualHomogeneousJostData.all_actual_positive_Dirichlet_roots_simple
#print axioms ActualHomogeneousJostData.all_actual_positive_Robin_roots_simple
#print axioms ActualHomogeneousJostData.all_actual_Dirichlet_roots_visible
end AdS4CFT3.Scalar.Thermal.Homogeneous
