import AdS4CFT3.ThermalHairHomogeneousPhysicalWeylSign
import AdS4CFT3.ThermalHairPolarWeylStrictDerivative

/-!
# Actual homogeneous strict Weyl slope and simple ordinary real Robin roots

The physical scalar flux supplies the genuine anti-Herglotz
inequality and reality on the positive real growth axis. The
already checked analytic strict derivative theorem then implies
the actual Dirichlet-free homogeneous Weyl susceptibility has
strictly negative radial-frequency derivative. Thus every real
Robin source zero on a Dirichlet-free branch is simple, with
the exact determinant derivative and retarded resolvent residue.
No numerical shooting uniqueness or static-reflection assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_Weyl_response_analytic
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈openLaplace) (an:J.α z≠0):
    AnalyticAt ℂ (actualDirichletResponse J.α J.β) z:=
  (J.BF_analytic B T zp).2.div (J.BF_analytic B T zp).1 an

theorem ActualHomogeneousJostData.actual_Weyl_derivative_strict_negative
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n) (an:J.α (n:ℂ)≠0):
    (deriv (actualDirichletResponse J.α J.β) (n:ℂ)).re<0:=by
  let f:=actualDirichletResponse J.α J.β
  have zp:(n:ℂ)∈openLaplace:=np
  have H:∀ᶠ z:ℂ in 𝓝 (n:ℂ),0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds np)
  apply analytic_antiHerglotz_strict_derivative (J.actual_Weyl_response_analytic B T zp an)
    (J.actual_Weyl_real_growth_axis B T np)
  · filter_upwards [H.filter_mono nhdsWithin_le_nhds] with z hz
    intro im
    exact (neg_of_mul_neg_right (J.actual_Weyl_strict_sign B T hz im.ne') im.le).le
  · have T0:Tendsto (fun t:ℝ=>(n:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (n:ℂ)):=
      (approach_ray_punctured n Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
    filter_upwards [T0.eventually H,self_mem_nhdsWithin] with t ht tp
    have e:0<((n:ℂ)+Complex.I*(t:ℂ)).im:=by simpa using tp
    exact neg_of_mul_neg_right (J.actual_Weyl_strict_sign B T ht e.ne') e.le
  · filter_upwards [self_mem_nhdsWithin] with t tp
    rw [←Complex.ofReal_add]
    exact J.actual_Weyl_real_growth_axis B T (by linarith [show 0<t from tp])

theorem ActualHomogeneousJostData.actual_Robin_source_derivative
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n κ:ℝ} (np:0<n) (an:J.α (n:ℂ)≠0)
    (zero:actualRobinSource κ J.α J.β (n:ℂ)=0):
    deriv (actualRobinSource κ J.α J.β) (n:ℂ)=
      -J.α (n:ℂ)*deriv (actualDirichletResponse J.α J.β) (n:ℂ):=by
  have zp:(n:ℂ)∈openLaplace:=np
  let f:=actualDirichletResponse J.α J.β
  have A:AnalyticAt ℂ f (n:ℂ):=J.actual_Weyl_response_analytic B T zp an
  have α:AnalyticAt ℂ J.α (n:ℂ):=(J.BF_analytic B T zp).1
  have dn:=α.continuousAt.eventually_ne an
  have eq:f (n:ℂ)=(κ:ℂ):=by
    unfold f actualDirichletResponse
    apply (div_eq_iff an).mpr
    unfold actualRobinSource at zero
    linear_combination -zero
  have E:actualRobinSource κ J.α J.β=ᶠ[𝓝 (n:ℂ)] fun z=>J.α z*((κ:ℂ)-f z):=by
    filter_upwards [dn] with z h
    unfold actualRobinSource f actualDirichletResponse
    field_simp [h] <;> ring
  have D:=(α.differentiableAt.hasDerivAt.fun_mul (A.differentiableAt.hasDerivAt.const_sub (κ:ℂ)))
    |>.congr_of_eventuallyEq E
  rw [D.deriv,eq,sub_self,mul_zero,zero_add]
  ring

theorem ActualHomogeneousJostData.actual_simple_Robin_growth_root
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n κ:ℝ} (np:0<n) (an:J.α (n:ℂ)≠0)
    (zero:actualRobinSource κ J.α J.β (n:ℂ)=0):
    deriv (actualRobinSource κ J.α J.β) (n:ℂ)≠0:=by
  have q:=J.actual_Weyl_derivative_strict_negative B T np an
  have ne:deriv (actualDirichletResponse J.α J.β) (n:ℂ)≠0:=by
    intro e
    rw [e,Complex.zero_re] at q
    exact (lt_irrefl _ q)
  rw [J.actual_Robin_source_derivative B T np an zero]
  exact mul_ne_zero (neg_ne_zero.mpr an) ne

#print axioms ActualHomogeneousJostData.actual_Weyl_derivative_strict_negative
#print axioms ActualHomogeneousJostData.actual_simple_Robin_growth_root
end AdS4CFT3.Scalar.Thermal.Homogeneous
