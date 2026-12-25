import AdS4CFT3.ThermalHairHomogeneousEFMetricRegularity

/-!
# A complete genuine regular advanced homogeneous metric/scalar mode

The actual selected Jost field now reconstructs its boundary-time
normalized lapse in the direct nonsingular EF metric. Its blackening
variation f is the true nonstatic momentum constraint and tends to
zero at the horizon. The perturbation of g_vv=-D²F therefore tends to
zero while that of g_vr=D has a finite limit. The actual advanced
scalar and its first derivative, lapse and lapse derivative have
their genuine regular tip traces, and the true original advanced
KG, Einstein null/momentum and angular rows hold everywhere outside.
This avoids claiming regularity of the singular diagonal-gauge
metric itself. The independent static J charge remains distinct.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def efMetricVariationVV (d s f ρ:ℝ→ℂ) (r:ℝ):ℂ:=
  -(d r)^2*(f r+2*black d s r*ρ r)

def efMetricVariationVR (d ρ:ℝ→ℂ) (r:ℝ):ℂ:=d r*ρ r

theorem actual_EF_metric_component_tangent (D F f ρ:ℂ):
    (-(tangent D (D*ρ))^2*tangent F f).snd= -D^2*(f+2*F*ρ)∧
      (tangent D (D*ρ)).snd=D*ρ:=by
  constructor
  · simp [pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]
    ring
  · rfl

theorem ActualHomogeneousJostData.actual_regular_EF_metric_scalar_mode
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace) (zn:z≠0):
    let h:=J.h z
    let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*h r
    ∃ρ:ℝ→ℂ,
      NonstaticConstraintRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) f ρ h (deriv h)∧
      ActualAdvancedLinearKGRow P.R z (realLift P.d) (realLift P.s) (realLift P.p)
        (realLift P.b) (realLift P.M) f ρ h (deriv h)∧
      (∀r>P.R,f r+(r:ℂ)*deriv f r+(r:ℂ)*f r*(deriv (realLift P.d) r/realLift P.d r)+
        (r:ℂ)*black (realLift P.d) (realLift P.s) r*deriv ρ r+
        2*(P.g:ℂ)*(r:ℂ)^2*realLift P.b r*h r=0)∧
      Tendsto ρ atTop (𝓝 0)∧
      Tendsto h (𝓝[>]P.R) (𝓝 1)∧
      Tendsto (deriv h) (𝓝[>]P.R) (𝓝 (Jost.indicial P.R J.k J.u0 z 1))∧
      Tendsto (deriv ρ) (𝓝[>]P.R)
        (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*Jost.indicial P.R J.k J.u0 z 1))∧
      Tendsto f (𝓝[>]P.R) (𝓝 0)∧
      Tendsto (efMetricVariationVV (realLift P.d) (realLift P.s) f ρ) (𝓝[>]P.R) (𝓝 0)∧
      Tendsto (efMetricVariationVR (realLift P.d) ρ) (𝓝[>]P.R) (𝓝 ((d₀:ℂ)*ρ P.R)):=by
  let h:=J.h z
  let f:=fun r:ℝ=>-2*(P.g:ℂ)*(r:ℂ)*black (realLift P.d) (realLift P.s) r*realLift P.p r*h r
  obtain ⟨ρ,ρcont,L,uv,ρtip⟩:=J.actual_advanced_normalized_regular_lapse B T zp
  obtain ⟨E,M⟩:=Jost.selected_spec J.background 1 (show 0≤z.re from zp)
  obtain ⟨C,K,A⟩:=reconstruct_actual_advanced_EF_Jost_master B zn M L
  have h0:Tendsto h (𝓝[>]P.R) (𝓝 1):=E.horizon ▸
    E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1:=E.regular_derivative J.background (show 0≤z.re from zp)
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have d0:Tendsto (realLift P.d) (𝓝[>]P.R) (𝓝 (d₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.lapseTip
  have s0:Tendsto (realLift P.s) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r=>(P.s r:ℂ)) _ _
    simpa only [realLift,Function.comp_def,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp sl
  have p0:Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 (p₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.scalarTip
  have rn:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]P.R) (𝓝 (P.R:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp nhdsWithin_le_nhds
  have black0:Tendsto (black (realLift P.d) (realLift P.s)) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (realLift P.s / realLift P.d) _ _
    simpa only [zero_div] using s0.div d0 (Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne')
  have f0:Tendsto f (𝓝[>]P.R) (𝓝 0):=by
    simpa only [f,mul_zero,zero_mul] using
      ((((rn.const_mul (-2*(P.g:ℂ))).mul black0).mul p0).mul h0)
  have ρ0:Tendsto ρ (𝓝[>]P.R) (𝓝 (ρ P.R)):=
    ρcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have VV:Tendsto (efMetricVariationVV (realLift P.d) (realLift P.s) f ρ) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r=>-(realLift P.d r)^2*(f r+2*black (realLift P.d) (realLift P.s) r*ρ r)) _ _
    simpa only [mul_zero,zero_mul,add_zero] using
      ((d0.pow 2).neg).mul (f0.add (((black0.const_mul (2:ℂ)).mul ρ0)))
  have VR:Tendsto (efMetricVariationVR (realLift P.d) ρ) (𝓝[>]P.R) (𝓝 ((d₀:ℂ)*ρ P.R)):=d0.mul ρ0
  exact ⟨ρ,C,K,A,uv,h0,h1,ρtip,f0,VV,VR⟩

#print axioms ActualHomogeneousJostData.actual_regular_EF_metric_scalar_mode
end AdS4CFT3.Scalar.Thermal.Homogeneous
