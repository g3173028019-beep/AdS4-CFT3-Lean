import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedBFLimits
import AdS4CFT3.ThermalHairHomogeneousStaticNormalizedPrimitive
import AdS4CFT3.ThermalHairHomogeneousLapseUVRate

/-!
# Actual boundary-normalized static lapse for the independent thermal charge

The global true forced field v has the genuine derivative
and strong BF decay. The actual radial Einstein lapse load
2γ r p v' is continuous on the exterior, integrable O(r^-3)
at the boundary, and has finite tip limit 2γ R p₀ v'_H.
The normalized regular primitive gives an actual continuous
metric lapse with fixed physical boundary time. No independent
metric source or lapse normalization constant is inserted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

def actualStaticLapseGradient (P:PhysicalWeylProblem) (v:ℝ→ℂ) (r:ℝ):ℂ:=
  2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv v r

theorem actual_static_forced_derivative_continuous {P:PhysicalWeylProblem}
    (B:WeylBackground P) {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    ContinuousOn (deriv v) (Ioi P.R):=by
  have M:ContinuousOn (scalarMomentum (realLift P.s) (deriv v)) (Ioi P.R):=
    fun r hr=>(H.master r hr).continuousAt.continuousWithinAt
  have I:ContinuousOn (fun r:ℝ=>(r:ℂ)) (Ioi P.R):=Complex.continuous_ofReal.continuousOn
  have S:ContinuousOn (realLift P.s) (Ioi P.R):=fun r hr=>(B.geom.speed r hr).continuousAt.continuousWithinAt
  have den:ContinuousOn (fun r:ℝ=>(r:ℂ)^2*realLift P.s r) (Ioi P.R):=(I.pow 2).mul S
  have ne(r:ℝ)(hr:r∈Ioi P.R):(r:ℂ)^2*realLift P.s r≠0:=
    mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne')) (B.geom.nonzeroSpeed r hr)
  apply (M.div den ne).congr
  intro r hr
  change deriv v r=scalarMomentum (realLift P.s) (deriv v) r/((r:ℂ)^2*realLift P.s r)
  unfold scalarMomentum
  exact (mul_div_cancel_left₀ _ (ne r hr)).symm

theorem actual_static_lapse_gradient_continuous {P:PhysicalWeylProblem}
    (B:WeylBackground P) {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    ContinuousOn (actualStaticLapseGradient P v) (Ioi P.R):=by
  have I:ContinuousOn (fun r:ℝ=>(r:ℂ)) (Ioi P.R):=Complex.continuous_ofReal.continuousOn
  have p:ContinuousOn (realLift P.p) (Ioi P.R):=fun r hr=>(B.geom.gradient r hr).continuousAt.continuousWithinAt
  exact ((continuousOn_const.mul I).mul p).mul (actual_static_forced_derivative_continuous B H)

theorem actual_static_lapse_gradient_BF_tail {P:PhysicalWeylProblem}
    (B:WeylBackground P) {v:ℝ→ℂ} {α β:ℂ}
    (BF:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β):
    ∃C t:ℝ,0≤C∧max P.R 1<t∧∀r≥t,‖actualStaticLapseGradient P v r‖≤C/r^3:=by
  obtain ⟨C,t,Cp,tp,H⟩:=actual_homogeneous_lapse_gradient_tail_bound B BF
  refine ⟨C,t,Cp,tp,?_⟩
  intro r hr
  have rr:=((le_max_left P.R 1).trans_lt tp).trans_le hr
  have E:actualStaticLapseGradient P v r=lapseModeGradient P (masterField v)
      (masterOpticalNormal (realLift P.s) v (deriv v)) r:=by
    unfold actualStaticLapseGradient lapseModeGradient
    rw [(scalar_master_readout_inverse (actual_homogeneous_background B) (v:=v) (u:=deriv v) rr).2]
  rw [E]
  exact H r hr

theorem actual_static_lapse_gradient_tip {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {v:ℝ→ℂ} {uH:ℂ} (H:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)):
    Tendsto (actualStaticLapseGradient P v) (𝓝[>]P.R)
      (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*uH)):=by
  have I:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have Q:Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 (p₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.scalarTip
  exact (((I.const_mul (2*(P.g:ℂ))).mul Q).mul H)

theorem actual_static_boundary_normalized_regular_lapse {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {v:ℝ→ℂ} {a J α β uH:ℂ} (H:ActualStaticForcedSolution P a J v)
    (BF:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β)
    (tip:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)):
    ∃ρ:ℝ→ℂ,Continuous ρ∧(∀r>P.R,HasDerivAt ρ (actualStaticLapseGradient P v r) r)∧
      Tendsto ρ atTop (𝓝 0)∧
      Tendsto (deriv ρ) (𝓝[>]P.R) (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*uH)):=by
  obtain ⟨C,t,Cp,tp,Hb⟩:=actual_static_lapse_gradient_BF_tail B BF
  exact normalized_regular_radial_primitive ((le_max_left P.R 1).trans_lt tp)
    (zero_lt_one.trans ((le_max_right P.R 1).trans_lt tp)) Cp
    (actual_static_lapse_gradient_continuous B H) (actual_static_lapse_gradient_tip T tip) Hb

#print axioms actual_static_boundary_normalized_regular_lapse
end AdS4CFT3.Scalar.Thermal.Homogeneous
