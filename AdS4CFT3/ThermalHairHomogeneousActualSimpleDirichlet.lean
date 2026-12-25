import AdS4CFT3.ThermalHairHomogeneousActualSimpleRobin

/-!
# Physical inverse Weyl response and simple homogeneous Dirichlet roots

The negative inverse of the true BF response β/α shares its strict
imaginary sign, including near an ordinary Dirichlet zero where β is
nonzero. This gives a strictly negative inverse-Weyl derivative,
hence a simple Dirichlet source zero and a positive real residue of
the actual Dirichlet response in the positive Laplace variable.
No sign of the exterior potential or conjectured absence of bound
states is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar Polar.Frequency
open scoped Topology

def actualInverseWeylResponse (α β:ℂ→ℂ) (z:ℂ):ℂ:=-(α z/β z)

theorem actual_inverse_Weyl_imaginary_identity (α β:ℂ→ℂ) (z:ℂ):
    (actualInverseWeylResponse α β z).im=
    (actualDirichletResponse α β z).im/Complex.normSq (actualDirichletResponse α β z):=by
  unfold actualInverseWeylResponse actualDirichletResponse
  rw [←inv_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]

theorem ActualHomogeneousJostData.actual_inverse_Weyl_sign
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈openLaplace) (zi:0<z.im):
    (actualInverseWeylResponse J.α J.β z).im<0:=by
  have neg:=neg_of_mul_neg_right (J.actual_Weyl_strict_sign B T zp zi.ne') zi.le
  have ne:actualDirichletResponse J.α J.β z≠0:=by
    intro eq
    rw [eq,Complex.zero_im] at neg
    exact lt_irrefl _ neg
  rw [actual_inverse_Weyl_imaginary_identity]
  exact div_neg_of_neg_of_pos neg (Complex.normSq_pos.mpr ne)

theorem ActualHomogeneousJostData.actual_inverse_Weyl_reality
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n):
    (actualInverseWeylResponse J.α J.β (n:ℂ)).im=0:=by
  rw [actual_inverse_Weyl_imaginary_identity,J.actual_Weyl_real_growth_axis B T np,zero_div]

theorem ActualHomogeneousJostData.actual_inverse_Weyl_derivative_strict_negative
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n) (bn:J.β (n:ℂ)≠0):
    (deriv (actualInverseWeylResponse J.α J.β) (n:ℂ)).re<0:=by
  let f:=actualInverseWeylResponse J.α J.β
  have zp:(n:ℂ)∈openLaplace:=np
  have A:AnalyticAt ℂ f (n:ℂ):=((J.BF_analytic B T zp).1.div (J.BF_analytic B T zp).2 bn).neg
  have H:∀ᶠ z:ℂ in 𝓝 (n:ℂ),0<z.re:=
    Complex.continuous_re.continuousAt.tendsto.eventually (Ioi_mem_nhds np)
  apply analytic_antiHerglotz_strict_derivative A (J.actual_inverse_Weyl_reality B T np)
  · filter_upwards [H.filter_mono nhdsWithin_le_nhds] with z hz zi
    exact (J.actual_inverse_Weyl_sign B T hz zi).le
  · have T0:Tendsto (fun t:ℝ=>(n:ℂ)+Complex.I*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (n:ℂ)):=
      (approach_ray_punctured n Complex.I Complex.I_ne_zero).mono_right nhdsWithin_le_nhds
    filter_upwards [T0.eventually H,self_mem_nhdsWithin] with t ht tp
    have e:0<((n:ℂ)+Complex.I*(t:ℂ)).im:=by simpa using tp
    exact J.actual_inverse_Weyl_sign B T ht e
  · filter_upwards [self_mem_nhdsWithin] with t tp
    rw [←Complex.ofReal_add]
    exact J.actual_inverse_Weyl_reality B T (by linarith [show 0<t from tp])

theorem ActualHomogeneousJostData.actual_Dirichlet_source_derivative
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n) (bn:J.β (n:ℂ)≠0) (zero:J.α (n:ℂ)=0):
    deriv J.α (n:ℂ)=-J.β (n:ℂ)*deriv (actualInverseWeylResponse J.α J.β) (n:ℂ):=by
  have zp:(n:ℂ)∈openLaplace:=np
  let f:=actualInverseWeylResponse J.α J.β
  have β:AnalyticAt ℂ J.β (n:ℂ):=(J.BF_analytic B T zp).2
  have A:AnalyticAt ℂ f (n:ℂ):=((J.BF_analytic B T zp).1.div β bn).neg
  have dn:=β.continuousAt.eventually_ne bn
  have eq:f (n:ℂ)=0:=by simp [f,actualInverseWeylResponse,zero]
  have E:J.α=ᶠ[𝓝 (n:ℂ)] fun z=>-J.β z*f z:=by
    filter_upwards [dn] with z h
    unfold f actualInverseWeylResponse
    field_simp [h] <;> ring
  have D:=((β.differentiableAt.hasDerivAt.neg).fun_mul A.differentiableAt.hasDerivAt).congr_of_eventuallyEq E
  rw [D.deriv,eq,mul_zero,zero_add]
  rfl

theorem ActualHomogeneousJostData.actual_simple_Dirichlet_growth_root
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0<n) (bn:J.β (n:ℂ)≠0) (zero:J.α (n:ℂ)=0):
    deriv J.α (n:ℂ)≠0:=by
  have q:=J.actual_inverse_Weyl_derivative_strict_negative B T np bn
  have ne:deriv (actualInverseWeylResponse J.α J.β) (n:ℂ)≠0:=by
    intro e
    rw [e,Complex.zero_re] at q
    exact (lt_irrefl _ q)
  rw [J.actual_Dirichlet_source_derivative B T np bn zero]
  exact mul_ne_zero (neg_ne_zero.mpr bn) ne

#print axioms ActualHomogeneousJostData.actual_inverse_Weyl_derivative_strict_negative
#print axioms ActualHomogeneousJostData.actual_simple_Dirichlet_growth_root
end AdS4CFT3.Scalar.Thermal.Homogeneous
