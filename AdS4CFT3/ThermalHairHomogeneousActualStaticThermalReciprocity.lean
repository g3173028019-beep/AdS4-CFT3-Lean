import AdS4CFT3.ThermalHairHomogeneousStaticThermalWronskian
import AdS4CFT3.ThermalHairHomogeneousStaticThermalWronskianBF
import AdS4CFT3.ThermalHairHomogeneousActualStaticMetric
import AdS4CFT3.ThermalHairHomogeneousActualEFBoundaryMetric
import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedCompleteness

/-!
# Actual independent static BF response and normalized horizon lapse reciprocity

For the actual independent static scalar and thermal
columns (h,q), integrate the sourced cross-Wronskian
via its proved constant radial combination. The
regular horizon momentum vanishes, and the UV lapse
normalization and scalar decay eliminate the other
terms at the boundary. Therefore
    β_h α_q−α_h β_q=ρ_h(R)/γ−2 R p_H.
Both sides are computed from true solutions; the
identity is valid also when the zero-frequency
Dirichlet or Robin source of h vanishes. This is a
genuine reciprocity relation between the thermal
charge source and the scalar-induced temperature.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_scalar_BF_field_zero {P:PhysicalWeylProblem}
    (B:WeylBackground P) {v:ℝ→ℂ} {α β:ℂ}
    (H:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β):
    Tendsto v atTop (𝓝 0):=by
  obtain ⟨C,t,Cp,tp,E⟩:=actual_homogeneous_scalar_BF_tail_bound B.mupos H
  apply norm_inverse_power_bound_zero_limit Cp (a:=t)
  intro r hr
  have rn:((r:ℂ))≠0:=Complex.ofReal_ne_zero.mpr ((zero_lt_one.trans tp).trans_le hr).ne'
  have e:scalarFromMaster (masterField v) r=v r:=by
    unfold scalarFromMaster masterField
    field_simp [rn]
  rw [←e]
  exact E r hr

theorem actual_static_thermal_Wronskian_tip_zero
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {h q:ℝ→ℂ} (H:ActualStaticForcedSolution P 1 0 h) (Q:ActualStaticForcedSolution P 0 1 q):
    Tendsto (actualStaticThermalWronskian P h q) (𝓝[>]P.R) (𝓝 0):=by
  obtain ⟨h0,h1⟩:=actual_static_forced_optical_horizon_trace A T H (A.actual_static_forced_regular_derivative_trace T H)
  obtain ⟨q0,q1⟩:=actual_static_forced_optical_horizon_trace A T Q (A.actual_static_forced_regular_derivative_trace T Q)
  have E:=(h0.mul q1).sub (h1.mul q0)
  simp only [mul_zero,zero_mul,sub_zero] at E
  exact E.congr' (Eventually.of_forall (fun _=>rfl))

theorem actual_static_thermal_conserved_tip
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {h q ρ:ℝ→ℂ} (H:ActualStaticForcedSolution P 1 0 h) (Q:ActualStaticForcedSolution P 0 1 q)
    (C:Continuous ρ):
    Tendsto (actualStaticThermalConserved P h q ρ) (𝓝[>]P.R)
      (𝓝 (ρ P.R/(P.g:ℂ)-2*(P.R:ℂ)*(p₀:ℂ))):=by
  have W:=actual_static_thermal_Wronskian_tip_zero A T H Q
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have P0:Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 (p₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.scalarTip
  have h:Tendsto h (𝓝[>]P.R) (𝓝 (1:ℂ)):=H.volterra.horizon ▸
    H.volterra.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ρ0:Tendsto ρ (𝓝[>]P.R) (𝓝 (ρ P.R)):=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E:=(W.sub (((I.mul P0).mul h).const_mul 2)).add (ρ0.div_const (P.g:ℂ))
  simp only [mul_one] at E
  rw [show 0-2*((P.R:ℂ)*(p₀:ℂ))+ρ P.R/(P.g:ℂ)=
    ρ P.R/(P.g:ℂ)-2*(P.R:ℂ)*(p₀:ℂ) by ring] at E
  apply E.congr'
  filter_upwards with r
  unfold actualStaticThermalConserved staticArealHairSlope
  ring

theorem actual_static_thermal_conserved_BF
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {h q ρ:ℝ→ℂ} {α β A D:ℂ}
    (H:HomogeneousBFTrace P.mu P.s (masterField h) (masterOpticalNormal (realLift P.s) h (deriv h)) α β)
    (Q:HomogeneousBFTrace P.mu P.s (masterField q) (masterOpticalNormal (realLift P.s) q (deriv q)) A D)
    (C:Tendsto ρ atTop (𝓝 0)):
    Tendsto (actualStaticThermalConserved P h q ρ) atTop (𝓝 (β*A-α*D)):=by
  have W:=actual_bilinear_cross_Wronskian_BF_limit B T H Q
  have p:=actual_homogeneous_radial_background_gradient_zero B
  have h:=actual_static_scalar_BF_field_zero B H
  have E:=(W.sub ((p.mul h).const_mul 2)).add (C.div_const (P.g:ℂ))
  simp only [zero_mul,mul_zero,zero_div,sub_zero,add_zero] at E
  apply E.congr'
  filter_upwards with r
  unfold actualStaticThermalConserved actualStaticThermalWronskian staticArealHairSlope
  ring

theorem actual_static_thermal_BF_reciprocity
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {h q ρ:ℝ→ℂ} {α β A1 D uH:ℂ}
    (H:ActualStaticMetricSolution P 1 0 α β uH h ρ)
    (Q:ActualStaticForcedSolution P 0 1 q)
    (F:HomogeneousBFTrace P.mu P.s (masterField q) (masterOpticalNormal (realLift P.s) q (deriv q)) A1 D):
    β*A1-α*D=ρ P.R/(P.g:ℂ)-2*(P.R:ℂ)*(p₀:ℂ):=by
  obtain ⟨c,C⟩:=actual_static_thermal_conserved_exterior B H.scalar Q H.constraints.density
  have tip:Tendsto (actualStaticThermalConserved P h q ρ) (𝓝[>]P.R) (𝓝 c):=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (C r hr).symm)
  have uv:Tendsto (actualStaticThermalConserved P h q ρ) atTop (𝓝 c):=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop P.R] with r hr
      exact (C r hr).symm)
  exact (tendsto_nhds_unique (actual_static_thermal_conserved_BF B T H.BF F H.lapseUV) uv).trans
    (tendsto_nhds_unique tip (actual_static_thermal_conserved_tip A T H.scalar Q H.lapseCont))

#print axioms actual_static_thermal_BF_reciprocity
end AdS4CFT3.Scalar.Thermal.Homogeneous
