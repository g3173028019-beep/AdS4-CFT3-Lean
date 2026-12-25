import AdS4CFT3.ThermalHairHomogeneousActualRobinPoleSign
import AdS4CFT3.ThermalHairHomogeneousActualAllSimpleRoots

/-!
# Every genuine homogeneous fixed-real-Robin growth pole is visible

Terminal-pair uniqueness implies the actual Robin numerator α
cannot vanish at any Robin source zero. The physical Robin
susceptibility has the exact strict imaginary sign supplied by
the same optical flux as the Dirichlet response. Hence all
positive real Robin source-free modes give simple physical
poles, with a positive real residue and the exact one-sided
signs. This complements the actual Dirichlet poles, not a
second independent bulk degree of freedom.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.all_actual_Robin_roots_visible
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {a κ:ℝ} (ap:0<a) (root:actualRobinSource κ J.α J.β (a:ℂ)=0):
    ∃g:ℂ→ℂ,AnalyticAt ℂ g (a:ℂ)∧0<(g (a:ℂ)).re∧(g (a:ℂ)).im=0∧
      (∀ᶠ z in 𝓝[≠](a:ℂ),actualRobinResponse κ J.α J.β z=g z/(z-(a:ℂ)))∧
      Tendsto (fun r:ℝ=>(actualRobinResponse κ J.α J.β (r:ℂ)).re) (𝓝[>]a) atTop∧
      Tendsto (fun r:ℝ=>(actualRobinResponse κ J.α J.β (r:ℂ)).re) (𝓝[<]a) atBot:=by
  let D:=actualRobinSource κ J.α J.β
  have az:(a:ℂ)∈openLaplace:=ap
  have an:J.α (a:ℂ)≠0:=fun e=>J.actual_Dirichlet_Robin_source_disjoint B T ap.le κ ⟨e,root⟩
  have A:AnalyticAt ℂ D (a:ℂ):=(analyticAt_const.mul (J.BF_analytic B T az).1).sub
    (J.BF_analytic B T az).2
  have E:∀ᶠ z:ℂ in 𝓝 (a:ℂ),0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds ap)
  have path:Tendsto (fun t:ℝ=>(a:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=
    (approach_ray_punctured a Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
  have dn:¬∀ᶠ z in 𝓝 (a:ℂ),D z=0:=by
    intro H
    obtain ⟨t,zp,z0,tp⟩:=((path.eventually E).and ((path.eventually H).and
      (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin))).exists
    have im:((a:ℂ)+Complex.I*(t:ℂ)).im≠0:=by simpa using tp.ne'
    exact (((J.response B T).no_nonreal_growth _ zp.le im).2 κ) z0
  have nn:¬∀ᶠ z in 𝓝 (a:ℂ),J.α z=0:=fun h=>an h.self_of_nhds
  obtain ⟨Q⟩:=quotient_orders_exist A (J.BF_analytic B T az).1 dn nn
  have dp:0<Q.determinantOrder:=Q.determinantZero.mp root
  have nz:Q.numeratorOrder=0:=by
    by_contra! ne
    exact an (Q.numeratorZero.mpr (Nat.pos_of_ne_zero ne))
  have vis:Q.numeratorOrder<Q.determinantOrder:=by rwa [nz]
  have S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(J.α z/D z).im≤0:=by
    filter_upwards [E.filter_mono nhdsWithin_le_nhds] with z hz zi
    exact (neg_of_mul_neg_right (J.actual_Robin_Weyl_strict_sign B T hz zi.ne' κ) zi.le).le
  have R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(J.α ((a:ℂ)+(t:ℂ))/D ((a:ℂ)+(t:ℂ))).im=0:=by
    filter_upwards [self_mem_nhdsWithin] with t tp
    rw [←Complex.ofReal_add]
    exact J.actual_Robin_Weyl_real_growth_axis B T (by linarith [show 0<t from tp]) κ
  obtain ⟨order,c,real,right,left⟩:=visible_excess_is_one Q vis S R
  have q:Q.determinantOrder-Q.numeratorOrder=1:=by omega
  have fact:=analytic_quotient_visible_factor vis Q.factor
  exact ⟨Q.coefficient,Q.analytic,c,real,by simpa only [actualRobinResponse,D,q,pow_one] using fact,right,left⟩

#print axioms ActualHomogeneousJostData.all_actual_Robin_roots_visible
end AdS4CFT3.Scalar.Thermal.Homogeneous
