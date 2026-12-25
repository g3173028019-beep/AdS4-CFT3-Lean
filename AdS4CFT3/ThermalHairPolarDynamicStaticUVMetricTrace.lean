import AdS4CFT3.ThermalHairPolarDynamicStaticUVPhysicalReadouts
import AdS4CFT3.ThermalHairPolarDynamicStaticPositiveGeometry
import AdS4CFT3.ThermalHairPolarSpectralEndTransfers

/-!
# Full actual metric trace of the normalized physical static UV ray

The actual EKG background derivative constraints supply
the true radial density law. The archived refined metric
and momentum estimates produce the physical
r H, r(C+H/2−m), r²J−2 z r m traces on the same
ordinary Cauchy ray, holomorphic in the frequency germ.
Unlike the leading metric source alone, this is the
complete original MetricTrace used in canonical physical
incoming packet definitions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer Frequency UniformBoundary DynamicChart StaticFrequency UVScale
open scoped Topology

theorem true_areal_density_of_constraint_geometry {R a k d₀ p₀ p₁ l₀ B₀ U₀ γ:ℝ}
    {d s Z p b M:ℝ→ℝ} (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ) (ra:R<a):
    ArealDensity a γ d s Z p:=by
  have D(r:ℝ)(hr:R<r):HasDerivAt d (d r*γ*r*(p r)^2) r:=by
    simpa [realLift,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.lapse r hr)
  have S(r:ℝ)(hr:R<r):HasDerivAt s (Z r-γ*r*(p r)^2*s r) r:=by
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r hr)
  refine ⟨fun r hr=>T.lapse r (ra.trans hr),fun r hr=>T.speed r (ra.trans hr),
    fun r hr=>(D r (ra.trans hr)).differentiableAt,fun r hr=>(S r (ra.trans hr)).differentiableAt,
    fun r hr=>real_redshift_from_constraint_geometry G (ra.trans hr) (T.lapse r (ra.trans hr)).ne',?_⟩
  intro r hr
  rw [(D r (ra.trans hr)).deriv]
  ring

theorem RealExterior.actual_full_metric_static_readouts {a g γ l:ℝ} {d s Z φ p:ℝ→ℝ}
    (H:RealExterior a d s Z φ p g) (D:ArealDensity a γ d s Z p) (F:GeometricRates d s Z φ p)
    {v:ℂ→Cell} {z₀:ℂ} (A:AnalyticAt ℂ v z₀):
    let y:=H.propagated γ l v
    let m:=terminal (angularTrace y)
    let hc:=terminal (shearCut y)
    let jc:=terminal (momentumCut d s y)
    AnalyticAt ℂ hc z₀∧AnalyticAt ℂ jc z₀∧
      (∀ᶠ z:ℂ in 𝓝 z₀,MetricTrace z (H.chart.solution γ l z (v z)) (m z) (hc z) (jc z)):=by
  let y:=H.propagated γ l v
  let m:=terminal (angularTrace y)
  let hc:=terminal (shearCut y)
  let jc:=terminal (momentumCut d s y)
  obtain ⟨ε,ep,c,M,L,ac,W,finite⟩:=H.construct_window F γ l A
  let Ω:=Metric.ball z₀ ε;have hz₀:z₀∈Ω:=Metric.mem_ball_self ep
  let T:=ε+‖z₀‖
  have bound(q:ℂ)(e:q∈Ω):‖q‖≤T:=by
    have dist:‖q-z₀‖<ε:=by simpa [Ω,Metric.mem_ball,dist_eq_norm] using e
    calc ‖q‖=‖q-z₀+z₀‖:=by rw [sub_add_cancel]
         _≤‖q-z₀‖+‖z₀‖:=norm_add_le ..
         _≤T:=add_le_add dist.le le_rfl
  obtain ⟨b,K,cb,N⟩:=W.metric_window (F.normalized_decay g).1 (Eventually.of_forall fun _=>rfl) T bound
  obtain ⟨b',K',bb,_,J⟩:=true_momentum_normal D F W T bound cb N
  have fd:∀ᶠ r:ℝ in atTop,DifferentiableOn ℂ (fun z=>y z r) Ω:=
    (eventually_ge_atTop a).mono (fun r hr=>finite r hr)
  refine ⟨(N.holomorphic_shear Metric.isOpen_ball fd hz₀).1,
    (momentum_holomorphic J Metric.isOpen_ball fd hz₀).1,?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ ep] with z hz
  let w:=H.chart.solution γ l z (v z)
  have us:=N.shear.has_limit hz
  have ua:=N.area_gain hz
  have uj:=actual_coordinate_momentum D F N J hz
  have sh:Tendsto (fun r:ℝ=>(r:ℂ)*w r 0) atTop (𝓝 (hc z)):=by
    apply us.congr'
    filter_upwards with r
    rfl
  have ar:Tendsto (fun r:ℝ=>(r:ℂ)*(w r 2+w r 0/2-m z)) atTop (𝓝 0):=by
    apply ua.congr'
    filter_upwards with r
    rfl
  have mom:Tendsto (fun r:ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m z) atTop (𝓝 (jc z)):=by
    apply uj.congr'
    filter_upwards with r
    rfl
  exact physical_metric_trace sh ar mom

#print axioms RealExterior.actual_full_metric_static_readouts
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
