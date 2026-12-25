import AdS4CFT3.ThermalHairHomogeneousEFMetricRegularity

/-!
# True homogeneous regular EF modes have zero boundary metric source

The actual strong scalar BF field is normalizable as φ=O(r^-1)
in the weak bound sufficient here. Its advanced phase differs
by exp(-z τ), uniformly bounded on the AdS exterior at every
fixed frequency in the closed Laplace half-plane. The background
radial scalar gradient has r p→0 and the metric F/r²→1.
The genuine time-dependent EF momentum constraint therefore
gives δF/r²→0. With the *constructed* lapse ρ→0 the perturbation
of the conformal boundary temporal metric also vanishes.
This connects the actual scalar-only retarded response to a
genuinely fixed boundary metric rather than an unspecified
gravitational boundary source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_advanced_field_UV_decay
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,‖J.h z r‖≤C/r:=by
  obtain ⟨M,a,Mp,ap,H⟩:=actual_homogeneous_scalar_BF_tail_bound B.mupos (J.physical_BF B T zp)
  let t:=max a (max P.R 1+1)
  have tr:P.R<t:=(le_max_left _ _).trans_lt
    ((lt_add_one (max P.R 1)).trans_le (le_max_right _ _))
  have tp:max P.R 1<t:=(lt_add_one _).trans_le (le_max_right _ _)
  let C:=Real.exp (-z.re*τ t)*M
  have Cp:0≤C:=mul_nonneg (Real.exp_nonneg _) Mp
  refine ⟨C,t,Cp,tp,?_⟩
  intro r hr
  have rr:=tr.trans_le hr
  have rp:=T.radius.trans rr
  have ra:a≤r:=(le_max_left _ _).trans hr
  have phase:‖Complex.exp (-z*(τ r:ℂ))‖≤Real.exp (-z.re*τ t):=by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (J.background.clock_mono tr rr hr) (neg_nonpos.mpr zp))
  have identity:J.h z r=Complex.exp (-z*(τ r:ℂ))*scalarFromMaster (J.ψ z) r:=by
    unfold ActualHomogeneousJostData.ψ masterField scalarFromMaster
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr rp.ne')]
    unfold ActualHomogeneousJostData.scalar Jost.staticField Jost.clockFactor
    rw [←mul_assoc,←Complex.exp_add,show -z*(τ r:ℂ)+z*(τ r:ℂ)=0 by ring,Complex.exp_zero,one_mul]
  rw [identity,norm_mul]
  calc
    _ ≤ Real.exp (-z.re*τ t)*(M/r):=mul_le_mul phase (H r ra) (norm_nonneg _) (Real.exp_nonneg _)
    _ = C/r:=by unfold C;ring

theorem norm_inverse_power_bound_zero_limit {f:ℝ→ℂ}
    {a C:ℝ} (Cp:0≤C) (H:∀r≥a,‖f r‖≤C/r):
    Tendsto f atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have L:Tendsto (fun r:ℝ=>C/r) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ((eventually_ge_atTop a).mono H) L

theorem ActualHomogeneousJostData.actual_advanced_boundary_field_zero
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    Tendsto (J.h z) atTop (𝓝 0):=by
  obtain ⟨C,a,Cp,ap,H⟩:=J.actual_advanced_field_UV_decay B T zp
  exact norm_inverse_power_bound_zero_limit Cp H

theorem actual_homogeneous_radial_background_gradient_zero {P:PhysicalWeylProblem}
    (B:WeylBackground P):
    Tendsto (fun r:ℝ=>(r:ℂ)*realLift P.p r) atTop (𝓝 0):=by
  obtain ⟨C,a,Cp,ap,H⟩:=actual_homogeneous_background_gradient_tail B
  apply norm_inverse_power_bound_zero_limit Cp (a:=max a 1)
  intro r hr
  have rp:0<r:=zero_lt_one.trans_le ((le_max_right _ _).trans hr)
  unfold realLift
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg rp.le]
  calc
    _ ≤ r*(C/r^2):=mul_le_mul_of_nonneg_left (H r ((le_max_left _ _).trans hr)) rp.le
    _ = C/r:=by field_simp [rp.ne'] <;> ring

theorem actual_homogeneous_blackening_scaled_limit {P:PhysicalWeylProblem}
    (B:WeylBackground P):
    Tendsto (fun r:ℝ=>black (realLift P.d) (realLift P.s) r/(r:ℂ)^2) atTop (𝓝 1):=by
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have D:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  have X:=Complex.continuous_ofReal.continuousAt.tendsto.comp S
  have Y:=Complex.continuous_ofReal.continuousAt.tendsto.comp D
  apply (show Tendsto (fun r:ℝ=>((P.s r/r^2:ℝ):ℂ)/(P.d r:ℂ)) atTop (𝓝 1)
    by
      change Tendsto ((fun r:ℝ=>((P.s r/r^2:ℝ):ℂ))/(fun r:ℝ=>(P.d r:ℂ))) _ _
      simpa only [Function.comp_def,Complex.ofReal_one,div_one] using
        X.div Y (Complex.ofReal_ne_zero.mpr one_ne_zero)).congr'
  filter_upwards with r
  unfold black realLift
  push_cast
  ring

theorem ActualHomogeneousJostData.actual_EF_blackening_zero_boundary_metric_source
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    Tendsto (fun r:ℝ=>(-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*
      realLift P.p r*J.h z r)/(r:ℂ)^2) atTop (𝓝 0):=by
  have F:=actual_homogeneous_blackening_scaled_limit B
  have p:=actual_homogeneous_radial_background_gradient_zero B
  have h:=J.actual_advanced_boundary_field_zero B T zp
  have L:=((F.mul p).mul h).const_mul (-2*(P.g:ℂ))
  apply (show Tendsto (fun r:ℝ=>-2*(P.g:ℂ)*((black (realLift P.d) (realLift P.s) r/(r:ℂ)^2)*
    ((r:ℂ)*realLift P.p r)*J.h z r)) atTop (𝓝 0) by
      simpa only [Function.comp_apply,Pi.mul_apply,mul_zero] using L).congr'
  filter_upwards with r
  ring

#print axioms ActualHomogeneousJostData.actual_EF_blackening_zero_boundary_metric_source
end AdS4CFT3.Scalar.Thermal.Homogeneous
