import AdS4CFT3.ThermalHairBaldBFCurrentScalarComplexProjection

/-! # Full physical two-channel bald source-free exclusion, real z≥0

At R=1 the scalar and gravitational sectors decouple.
For z>0 the true current canonical incoming condition
gives the original gravitational master tip decay and
the required scalar value and momentum limits. At z=0
use the separate true undivided static equations and
advanced regularity. The exact physical mixed scalar BF
coupling above the homogeneous threshold and zero metric
source eliminate both actual physical polar degrees of
freedom, not just the scalar series branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology
open AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

theorem bald_current_full_real_growth_no_Robin
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam z γ μ κ:ℝ} {w:ℝ→Cell} {α β h j:ℂ}
    (lp:0<lam) (zp:0<z) (gp:0<γ) (mp:0<μ)
    (κp:3*Real.log 2+Real.log μ≤κ)
    (E:Bald.Einstein (fun _=> -(9/4:ℂ)) γ lam z w)
    (I:∀i,Tendsto (fun r=>reducedCanonicalCurve (fun _=>1) Bald.speed (fun t=>2*(t:ℂ)) (fun _=>0) (fun _=>0)
      γ lam z w r i) (𝓝[>](1:ℝ)) (𝓝 0))
    (B:MetricTrace (z:ℂ) w 0 h j)
    (BF:BFPacket (dynBFLog μ) dynBFWeight Bald.speed w α β) (Robin:(κ:ℂ)*α=β):
    ∀r>1,w r=0:=by
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have gn:(2:ℂ)*(γ:ℂ)≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr gp.ne')
  have V:Tendsto (fun r=>w r 3) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply (I 1).congr'
    exact Eventually.of_forall fun r=>congrArg (fun v:PhaseCell=>v 1) (bald_reduced_canonical_readout (γ:=(γ:ℂ)) (z:=(z:ℂ)) ln w r)
  have N0:Tendsto (fun r=>2*(γ:ℂ)*w r 4) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply (I 3).congr'
    exact Eventually.of_forall fun r=>congrArg (fun v:PhaseCell=>v 3) (bald_reduced_canonical_readout (γ:=(γ:ℂ)) (z:=(z:ℂ)) ln w r)
  have N:Tendsto (fun r=>w r 4) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply (show Tendsto (fun r=>2*(γ:ℂ)*w r 4/(2*(γ:ℂ))) (𝓝[>](1:ℝ)) (𝓝 0) by simpa using N0.div_const (2*(γ:ℂ))).congr'
    exact Eventually.of_forall fun r=>by field_simp [gn,Complex.ofReal_ne_zero.mpr gp.ne']
  have met:=bald_current_canonical_graviton_no_growth lp (show 0<(z:ℂ).re by simpa using zp) E I B
  have sc:=current_bald_complex_scalar_no_Robin Ref lp zp.le mp κp (bald_dynamic_scalar_complex_rows E) V N BF Robin
  intro r hr
  obtain ⟨w0,w1,w2⟩:=met r hr
  obtain ⟨w3,w4⟩:=sc r hr
  funext i
  fin_cases i <;> first | exact w0 | exact w1 | exact w2 | exact w3 | exact w4

theorem bald_current_full_static_no_Robin
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam γ μ κ:ℝ} {w:ℝ→Cell} {α β h j:ℂ} {a:ℝ→Advanced} {tip:Advanced}
    (lp:0<lam) (mp:0<μ)
    (κp:3*Real.log 2+Real.log μ≤κ)
    (E:Bald.Static.Equations lam γ (fun _=> -(9/4:ℂ)) w)
    (I:Bald.Static.Regular w a tip)
    (B:MetricTrace 0 w 0 h j)
    (BF:BFPacket (dynBFLog μ) dynBFWeight Bald.speed w α β) (Robin:(κ:ℂ)*α=β):
    ∀r>1,w r=0:=by
  have V:Tendsto (fun r=>w r 3) (𝓝[>](1:ℝ)) (𝓝 tip.matter):=by
    have H:Tendsto (fun r=>(a r).matter) (𝓝[>](1:ℝ)) (𝓝 tip.matter):=tendsto_pi_nhds.mp I.finite 1
    apply H.congr'
    filter_upwards [I.metric] with r eq
    rw [eq]
    simp [stationary,pack]
  have RT:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>](1:ℝ)) (𝓝 (1:ℂ)):=by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have F0:Tendsto (fun r:ℝ=>Bald.f (r:ℂ)) (𝓝[>](1:ℝ)) (𝓝 0):=by
    unfold Bald.f
    simpa using (RT.pow 2).sub_const 1
  have H:Tendsto (fun r:ℝ=>(a r).normal) (𝓝[>](1:ℝ)) (𝓝 tip.normal):=tendsto_pi_nhds.mp I.finite 3
  have N:Tendsto (fun r=>w r 4) (𝓝[>](1:ℝ)) (𝓝 0):=by
    apply (show Tendsto (fun r:ℝ=>(r:ℂ)^2*(Bald.f r*(a r).normal)) (𝓝[>](1:ℝ)) (𝓝 0) by simpa using (RT.pow 2).mul (F0.mul H)).congr'
    filter_upwards [I.metric] with r eq
    rw [eq]
    simp [stationary,pack]
  have met:=Bald.Static.no_static_normalizable lp E I B
  have sc:=current_bald_complex_scalar_no_Robin Ref lp le_rfl mp κp (bald_static_scalar_complex_rows E) V N BF Robin
  intro r hr
  obtain ⟨w0,w1,w2⟩:=met r hr
  obtain ⟨w3,w4⟩:=sc r hr
  funext i
  fin_cases i <;> first | exact w0 | exact w1 | exact w2 | exact w3 | exact w4

#print axioms bald_current_full_real_growth_no_Robin
#print axioms bald_current_full_static_no_Robin
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

