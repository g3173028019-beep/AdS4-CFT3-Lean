import AdS4CFT3.ThermalHairHomogeneousConstraintGeometryRealJets
import AdS4CFT3.ThermalHairPolarMellinBackreaction
import Mathlib.Analysis.Calculus.LHopital

/-!
# True horizon packet from original geometry and ordinary finite tip data

From the real physical geometry and finite one-sided
tip values plus the actual finite normal-speed limit,
the simple-speed ratio S/(r−R) need not be assumed:
it follows by the ordinary right-sided L'Hôpital
theorem. The density tip l=γ R p_H² follows directly
from the original lapse constraint. The exterior
continuity conditions follow from the genuine
derivative rows. This constructs the full current
HorizonLimits packet from regular physical horizon
data with nonextremal speed and finite scalar normal.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart
open Polar.Frequency
open scoped Topology

theorem actual_simple_speed_ratio_from_derivative
    {R k:ℝ} {s:ℝ→ℝ} (S0:Tendsto s (𝓝[>]R) (𝓝 0))
    (D:∀r>R,DifferentiableAt ℝ s r)
    (S1:Tendsto (deriv s) (𝓝[>]R) (𝓝 k)):
    Tendsto (fun r=>s r/(r-R)) (𝓝[>]R) (𝓝 k):=by
  have I:Tendsto (fun x:ℝ=>x) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have Z:Tendsto (fun x:ℝ=>x-R) (𝓝[>]R) (𝓝 0):=by simpa only [sub_self] using I.sub_const R
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=deriv s) (g':=fun _=>1)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (D r hr).hasDerivAt
  · exact Eventually.of_forall fun r=>(hasDerivAt_id' r).sub_const R
  · exact Eventually.of_forall fun _=>one_ne_zero
  · exact S0
  · exact Z
  · simpa only [div_one] using S1

theorem actual_horizon_density_from_geometry
    {R γ p₀:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:RealConstraintFirstJets R γ d s Z p b M)
    (dp:∀r>R,0<d r)
    (P:Tendsto p (𝓝[>]R) (𝓝 p₀)):
    Tendsto (fun r=>deriv d r/d r) (𝓝[>]R) (𝓝 (γ*R*p₀^2)):=by
  have I:Tendsto (fun x:ℝ=>x) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have E:=(I.const_mul γ).mul (P.pow 2)
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(G.lapse r hr).deriv]
  field_simp [(dp r hr).ne']

theorem actual_horizon_limits_from_regular_geometry
    {R γ k d₀ p₀ p₁ B₀ U₀:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:RealConstraintFirstJets R γ d s Z p b M)
    (rp:0<R) (kp:0<k) (d0p:0<d₀)
    (dp:∀r>R,0<d r) (sp:∀r>R,0<s r)
    (MC:∀r>R,ContinuousAt M r)
    (S0:Tendsto s (𝓝[>]R) (𝓝 0))
    (S1:Tendsto (deriv s) (𝓝[>]R) (𝓝 k))
    (D0:Tendsto d (𝓝[>]R) (𝓝 d₀))
    (P0:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (P1:Tendsto (deriv p) (𝓝[>]R) (𝓝 p₁))
    (B0:Tendsto b (𝓝[>]R) (𝓝 B₀))
    (U0:Tendsto M (𝓝[>]R) (𝓝 U₀)):
    HorizonLimits R k d₀ p₀ p₁ (γ*R*p₀^2) B₀ U₀ d s p b M:=by
  refine ⟨rp,kp,d0p,sp,dp,fun r hr=>(G.speed r hr).continuousAt,
    fun r hr=>G.speed_deriv_cont hr,
    fun r hr=>(G.lapse r hr).continuousAt,fun r hr=>G.lapse_deriv_cont hr,
    fun r hr=>(G.gradient r hr).continuousAt,fun r hr=>G.gradient_deriv_cont hr (rp.trans hr).ne' (sp r hr).ne',
    fun r hr=>(G.force r hr).continuousAt,MC,?_,S1,actual_horizon_density_from_geometry G dp P0,
    D0,P0,P1,B0,U0⟩
  exact actual_simple_speed_ratio_from_derivative S0 (fun r hr=>(G.speed r hr).differentiableAt) S1

#print axioms actual_simple_speed_ratio_from_derivative
#print axioms actual_horizon_limits_from_regular_geometry
end AdS4CFT3.Scalar.Thermal.Homogeneous
