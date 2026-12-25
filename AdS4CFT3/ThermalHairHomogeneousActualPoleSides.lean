import AdS4CFT3.ThermalHairHomogeneousActualSimpleRobin
import AdS4CFT3.ThermalHairPolarWeylMeromorphicLocal

/-!
# True homogeneous simple pole and positive real residue

A positive-frequency Dirichlet determinant zero whose actual
BF response coefficient is nonzero has no removable pole.
The exact anti-Herglotz sign of the homogeneous master forces a
simple visible pole of the physical scalar response, with positive
real residue and the two rigorous one-sided divergences.
The true common-terminal exclusion removes the nonzero-numerator
premise in the final physical connector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_visible_Dirichlet_pole
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a:ℝ} (ap:0<a) (root:J.α (a:ℂ)=0) (bn:J.β (a:ℂ)≠0):
    ∃g:ℂ→ℂ,AnalyticAt ℂ g (a:ℂ)∧0<(g (a:ℂ)).re∧(g (a:ℂ)).im=0∧
      (∀ᶠ z in 𝓝[≠](a:ℂ),actualDirichletResponse J.α J.β z=g z/(z-(a:ℂ)))∧
      Tendsto (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (𝓝[>]a) atTop∧
      Tendsto (fun r:ℝ=>(actualDirichletResponse J.α J.β (r:ℂ)).re) (𝓝[<]a) atBot:=by
  have az:(a:ℂ)∈openLaplace:=ap
  have E:∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds ap)
  have path:Tendsto (fun t:ℝ=>(a:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=
    (approach_ray_punctured a Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
  have dn:¬∀ᶠ z in 𝓝 (a:ℂ),J.α z=0:=by
    intro H
    obtain ⟨t,zp,z0,tp⟩:=((path.eventually E).and ((path.eventually H).and
      (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin))).exists
    have im:((a:ℂ)+Complex.I*(t:ℂ)).im≠0:=by simpa using tp.ne'
    exact (((J.response B T).no_nonreal_growth _ zp.le im).1) z0
  have nn:¬∀ᶠ z in 𝓝 (a:ℂ),J.β z=0:=fun h=>bn h.self_of_nhds
  obtain ⟨Q⟩:=quotient_orders_exist (J.BF_analytic B T az).1 (J.BF_analytic B T az).2 dn nn
  have dp:0<Q.determinantOrder:=Q.determinantZero.mp root
  have nz:Q.numeratorOrder=0:=by
    by_contra! ne
    exact bn (Q.numeratorZero.mpr (Nat.pos_of_ne_zero ne))
  have vis:Q.numeratorOrder<Q.determinantOrder:=by rwa [nz]
  have S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(J.β z/J.α z).im≤0:=by
    filter_upwards [E.filter_mono nhdsWithin_le_nhds] with z hz zi
    exact (neg_of_mul_neg_right (J.actual_Weyl_strict_sign B T hz zi.ne') zi.le).le
  have R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(J.β ((a:ℂ)+(t:ℂ))/J.α ((a:ℂ)+(t:ℂ))).im=0:=by
    filter_upwards [self_mem_nhdsWithin] with t tp
    rw [←Complex.ofReal_add]
    exact J.actual_Weyl_real_growth_axis B T (by linarith [show 0<t from tp])
  obtain ⟨order,c,real,right,left⟩:=visible_excess_is_one Q vis S R
  have q:Q.determinantOrder-Q.numeratorOrder=1:=by omega
  have fact:=analytic_quotient_visible_factor vis Q.factor
  exact ⟨Q.coefficient,Q.analytic,c,real,by simpa only [actualDirichletResponse,q,pow_one] using fact,right,left⟩

#print axioms ActualHomogeneousJostData.actual_visible_Dirichlet_pole
end AdS4CFT3.Scalar.Thermal.Homogeneous
