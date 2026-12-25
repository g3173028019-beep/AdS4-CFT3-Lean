import AdS4CFT3.ThermalHairHomogeneousActualRobinHighGrowth
import AdS4CFT3.ThermalHairHomogeneousPhysicalWeylSign

/-!
# Genuine homogeneous growing Weyl response tends to minus infinity

The quantitative deformed BF Riccati comparison has a
background-dependent but fixed C,D,a. At all sufficiently
large actual growth frequencies its positive normalized slope
is nonzero and the true real susceptibility tends to -∞.
This gives the explicit high endpoint required to close the
last real pole-free Robin band, without imposing a stability
or sign assumption at the static endpoint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_real_projective_ratio {α β:ℂ} (ap:0<α.re) (real:(β/α).im=0):
    (β/α).re=β.re/α.re:=by
  have an:α≠0:=fun z=>by rw [z,Complex.zero_re] at ap;exact lt_irrefl _ ap
  have e:β/α*α=β:=div_mul_cancel₀ _ an
  have eq:=congrArg Complex.re e
  rw [Complex.mul_re,real,zero_mul,sub_zero] at eq
  exact (eq_div_iff ap.ne').mpr eq

theorem ActualHomogeneousJostData.actual_Weyl_high_limit
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    (∀ᶠ n:ℝ in atTop,0<(J.α (n:ℂ)).re)∧
      Tendsto (fun n:ℝ=>(actualDirichletResponse J.α J.β (n:ℂ)).re) atTop atBot:=by
  obtain ⟨C,Cp,CB⟩:=actual_homogeneous_deformed_global_bound P T B
  let C':=C+1
  have C'p:0<C':=by dsimp [C'];linarith
  have lower(r:ℝ)(hr:P.R<r):-C'≤actualHomogeneousDeformedPotential P r:=by
    have h:=CB r hr
    rw [Real.norm_eq_abs] at h
    have q:-(actualHomogeneousDeformedPotential P r)≤C:=(neg_le_abs _).trans h
    dsimp [C'];linarith
  obtain ⟨D,a,Dp,ap,rate⟩:=actual_BF_metric_weight_tail_rate B T
  have a0:0<a:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt ap)
  have H:∀ᶠ n:ℝ in atTop,0<(J.α (n:ℂ)).re∧
      (actualDirichletResponse J.α J.β (n:ℂ)).re<
        n/Real.sqrt (n^2-C')-Real.log (n/P.mu)+D/n^2:=by
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (Real.sqrt C'+1)] with n na ns
    have np:0<n:=a0.trans_le na
    have nc:C'<n^2:=by nlinarith [Real.sq_sqrt C'p.le,Real.sqrt_nonneg C']
    have closed:(n:ℂ)∈closedLaplace:=np.le
    obtain ⟨A,ratio⟩:=actual_homogeneous_Robin_growth_quantitative B T C'p Dp ap lower
      (fun r hr=>(rate r hr).2) na nc (J.real_rows B T closed)
      (J.physical_rows B T closed).2 (J.physical_BF B T closed)
    refine ⟨A,?_⟩
    rw [show (actualDirichletResponse J.α J.β (n:ℂ)).re=(J.β (n:ℂ)).re/(J.α (n:ℂ)).re from
      actual_real_projective_ratio A (J.actual_Weyl_real_growth_axis B T np)]
    exact ratio
  refine ⟨H.mono (fun _ h=>h.1),?_⟩
  have L:=actual_homogeneous_Robin_bound_expression_atBot (C:=C') (D:=D) B.mupos
  apply tendsto_atBot.2
  intro b
  filter_upwards [H,L.eventually (eventually_lt_atBot b)] with n hn hb
  exact (hn.2.trans hb).le

#print axioms ActualHomogeneousJostData.actual_Weyl_high_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
