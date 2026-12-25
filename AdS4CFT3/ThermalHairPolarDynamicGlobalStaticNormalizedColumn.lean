import AdS4CFT3.ThermalHairPolarDynamicActualSeedPhysicalRows
import AdS4CFT3.ThermalHairPolarDynamicActualPhysicalRayGluing
import AdS4CFT3.ThermalHairPolarDynamicStaticUVMetricTrace
import AdS4CFT3.ThermalHairPolarDynamicNormalizedFrequencyUVGerm
import AdS4CFT3.ThermalHairPolarDynamicAdvancedPacketAdapter
import AdS4CFT3.ThermalHairPolarDynamicClosedAdvancedTracePair

/-!
# True globally glued physical advanced column in a static frequency germ

Start with the genuine analytic horizon normalized
(C,V) advanced seed. Its actual five projected and
constraint-closed stationary equations hold on the
regular tip slab at Re z>0. Match its exact ordinary
center to the original entire exterior Cauchy ray.
The resulting full original OnShell field has the
original advanced normalization and true subleading
metric / strong scalar BF boundary data, not merely
an arbitrary analytical exterior solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window FiniteTransfer Frequency UniformBoundary UVScale
open scoped Topology

theorem actual_seed_component_horizon_limit {R t:ℝ} {rt:R≤t} (f:SlabPath R t):
    Tendsto (extendPath rt f) (𝓝[>]R) (𝓝 (f (horizonPoint rt))):=by
  have E:extendPath rt f R=f (horizonPoint rt):=extend_at f ⟨le_rfl,rt⟩
  rw [←E]
  exact (extend_continuous f).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_global_normalized_column_closed_full_of_center
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {C V z₀:ℂ}
    (K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let hc:=terminal (shearCut y)
    let jc:=terminal (momentumCut d s y)
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    AnalyticAt ℂ hc z₀∧AnalyticAt ℂ jc z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0≤z.re→z≠0→
      FullRegularAdvancedColumn P z (m z) (α z) (β z) (hc z) (jc z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V):=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  have zp:=true_exterior_enthalpy_redshift_positive T G
  have Zn(r:ℝ)(hr:R<r):Z r≠0:=(zp.2.1 r hr).ne'
  let H:=E K.center K.centerInterior.1
  let y:=H.propagated γ l K.sample
  let m:=terminal (angularTrace y)
  let α:=terminal (slopeTrace y)
  let β:=scalePart μ y
  let a:=fun z:ℂ=>fun r:ℝ=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
  let tip:=fun z:ℂ=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
  let h:=fun z:ℂ=>fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  let u:=fun z:ℂ=>fun r:ℝ=>stationary r (s r) z (h z r) (a z r)
  let w:=fun z:ℂ=>fun r:ℝ=>if r≤K.center then u z r else H.chart.solution γ l z (K.sample z) r
  have U:=H.actual_analytic_BF_and_metric_source F γ l K.sampleAnalytic mp
  have D:=true_areal_density_of_constraint_geometry T G K.centerInterior.1
  have MT:=H.actual_full_metric_static_readouts (l:=l) D F K.sampleAnalytic
  refine ⟨U.1,U.2.1,U.2.2.1,MT.1,MT.2.1,?_⟩
  filter_upwards [K.seedNormalized,U.2.2.2,MT.2.2] with z seed uv mt
  intro nonnegative zn
  have rows:=actual_closed_frequency_seed_complete_original_rows T G clock gp lp K nonnegative zn seed
  have eq:u z K.center=K.sample z:=by
    rw [K.sampleIdentity]
    dsimp [u,a,h]
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self K.centerInterior)]
  have J(r:ℝ)(hr:r∈Ioo R K.tipSlab):HasDerivAt (u z)
      (velocity r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) (quarticHessian g (φ r)) γ l z (u z r)) r:=(rows r hr).1
  have constraint(r:ℝ)(hr:r∈Ioo R K.tipSlab):
      diagonal r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) γ l z (u z r)=0:=(rows r hr).2.1
  have glue:=H.glue_actual_original_field G K.centerInterior.1 K.centerInterior.2 Zn zn J constraint
  dsimp only at glue
  rw [eq] at glue
  have W:OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p)
      (realLift P.b) (realLift P.M) P.g P.lam z (w z):=glue.1
  have rela:∀ᶠ r:ℝ in 𝓝[>]R,w z r=stationary r (s r) z (h z r) (a z r):=by
    filter_upwards [Ioo_mem_nhdsGT K.centerInterior.1] with r hr
    exact glue.2.1 r hr.2.le
  have tipLim:IngoingDataLimits R (a z) (tip z):=
    ⟨actual_seed_component_horizon_limit (K.seeds z).area,
     actual_seed_component_horizon_limit (K.seeds z).scalar,
     actual_seed_component_horizon_limit (K.seeds z).shift,
     actual_seed_component_horizon_limit (K.seeds z).scalarNormal,
     actual_seed_component_horizon_limit (K.seeds z).metric⟩
  have tail:∀ᶠ r:ℝ in atTop,w z r=H.chart.solution γ l z (K.sample z) r:=
    (eventually_gt_atTop K.center).mono (fun r hr=>glue.2.2 r hr)
  have mt':MetricTrace z (w z) (m z) (terminal (shearCut y) z) (terminal (momentumCut d s y) z):=by
    constructor
    · apply mt.angular.congr'
      filter_upwards [tail] with r e
      rw [e]
    · apply mt.lapse.congr'
      filter_upwards [tail] with r e
      rw [e]
    · apply mt.shift.congr'
      filter_upwards [tail] with r e
      rw [e]
    · apply mt.size.congr'
      filter_upwards [tail] with r e
      rw [e]
    · apply mt.current.congr'
      filter_upwards [tail] with r e
      rw [e]
  have bf:BFPacket (dynBFLog μ) dynBFWeight (realLift s) (w z) (α z) (β z):=by
    constructor
    · apply uv.2.response.congr'
      filter_upwards [tail] with r e
      rw [e]
    · apply uv.2.normal.congr'
      filter_upwards [tail] with r e
      rw [e]
  have volume:Tendsto (fun r=>(a z r).volumeJet) (𝓝[>]R) (𝓝 (tip z).volumeJet):=
    actual_seed_component_horizon_limit (K.seeds z).areaNormal
  have slope:∀ᶠ r:ℝ in 𝓝[>]R,offSlope r (d r) (s r) (Z r) (p r) γ l z (w z r)=
      sizeNormal (s r) z (h z r) (a z r):=by
    filter_upwards [rela,Ioo_mem_nhdsGT K.centerInterior.1] with r e hr
    rw [e]
    exact (rows r ⟨hr.1,hr.2.trans K.centerInterior.2⟩).2.2
  exact ⟨⟨⟨W,rela,tipLim,⟨_,_,mt'⟩,bf⟩,mt',volume,slope⟩,seed.areaPrimitive.1,seed.scalarPrimitive.1⟩

theorem actual_global_normalized_column_full_of_center
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {C V z₀:ℂ}
    (K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let hc:=terminal (shearCut y)
    let jc:=terminal (momentumCut d s y)
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    AnalyticAt ℂ hc z₀∧AnalyticAt ℂ jc z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→
      AdvancedPhysicalColumn P z (m z) (α z) (β z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V∧MetricTrace z (w z) (m z) (hc z) (jc z)):=by
  have H:=actual_global_normalized_column_closed_full_of_center T G clock gp lp E F mp K
  refine ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,?_⟩
  filter_upwards [H.2.2.2.2.2] with z eq zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  obtain ⟨Q,c,v⟩:=eq zp.le zn
  exact ⟨Q.physical,c,v,Q.metricTrace⟩

theorem actual_global_normalized_column_of_center
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {C V z₀:ℂ}
    (K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→
      AdvancedPhysicalColumn P z (m z) (α z) (β z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V):=by
  have H:=actual_global_normalized_column_full_of_center T G clock gp lp E F mp K
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.2.2.mono (fun z h hz=>
    ⟨(h hz).1,(h hz).2.1,(h hz).2.2.1⟩)⟩



theorem actual_global_static_normalized_column
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) (C V:ℂ):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃K:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T γ l C V,
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m 0∧AnalyticAt ℂ α 0∧AnalyticAt ℂ β 0∧
    (∀ᶠ z:ℂ in 𝓝 0,0<z.re→
      AdvancedPhysicalColumn P z (m z) (α z) (β z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V):=by
  obtain ⟨K⟩:=actual_horizon_static_center_certificate (τ:=τ) T G lp C V
  exact ⟨K,actual_global_normalized_column_of_center T G clock gp lp E F mp K.asFrequency⟩

theorem actual_global_frequency_normalized_column
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {z₀:ℂ} (zp:0≤z₀.re) (C V:ℂ):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀,
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→
      AdvancedPhysicalColumn P z (m z) (α z) (β z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V):=by
  obtain ⟨K⟩:=actual_frequency_horizon_center_certificate (τ:=τ) T G lp zp C V
  exact ⟨K,actual_global_normalized_column_of_center T G clock gp lp E F mp K⟩

theorem actual_global_frequency_normalized_full_column
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {z₀:ℂ} (zp:0≤z₀.re) (C V:ℂ):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀,
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let hc:=terminal (shearCut y)
    let jc:=terminal (momentumCut d s y)
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    AnalyticAt ℂ hc z₀∧AnalyticAt ℂ jc z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0<z.re→
      AdvancedPhysicalColumn P z (m z) (α z) (β z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V∧MetricTrace z (w z) (m z) (hc z) (jc z)):=by
  obtain ⟨K⟩:=actual_frequency_horizon_center_certificate (τ:=τ) T G lp zp C V
  exact ⟨K,actual_global_normalized_column_full_of_center T G clock gp lp E F mp K⟩

theorem actual_global_frequency_regular_full_column
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤γ) (lp:0<l)
    (E:∀a>R,RealExterior a d s Z φ p g) (F:GeometricRates d s Z φ p)
    {μ:ℝ} (mp:0<μ) {z₀:ℂ} (zp:0≤z₀.re) (C V:ℂ):
    let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
    ∃K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V z₀,
    let H:=E K.center K.centerInterior.1
    let y:=H.propagated γ l K.sample
    let m:=terminal (angularTrace y)
    let α:=terminal (slopeTrace y)
    let β:=scalePart μ y
    let hc:=terminal (shearCut y)
    let jc:=terminal (momentumCut d s y)
    let a:=fun z r=>advancedAt (K.seeds z) (projIcc R K.tipSlab K.tipOrdinary.le r)
    let A:=fun z=>advancedAt (K.seeds z) (horizonPoint K.tipOrdinary.le)
    let w:=fun (z:ℂ) (r:ℝ)=>if r≤K.center then stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a z r)
      else H.chart.solution γ l z (K.sample z) r
    AnalyticAt ℂ m z₀∧AnalyticAt ℂ α z₀∧AnalyticAt ℂ β z₀∧
    AnalyticAt ℂ hc z₀∧AnalyticAt ℂ jc z₀∧
    (∀ᶠ z:ℂ in 𝓝 z₀,0≤z.re→z≠0→
      FullRegularAdvancedColumn P z (m z) (α z) (β z) (hc z) (jc z) (w z)
        (fun r=>Complex.exp (z*(τ r:ℂ))) (a z) (A z) ∧
      (A z).size=C∧(A z).matter=V):=by
  obtain ⟨K⟩:=actual_frequency_horizon_center_certificate (τ:=τ) T G lp zp C V
  exact ⟨K,actual_global_normalized_column_closed_full_of_center T G clock gp lp E F mp K⟩

#print axioms actual_global_normalized_column_closed_full_of_center
#print axioms actual_global_frequency_regular_full_column
#print axioms actual_global_normalized_column_full_of_center
#print axioms actual_global_frequency_normalized_full_column
#print axioms actual_global_normalized_column_of_center
#print axioms actual_global_static_normalized_column
#print axioms actual_global_frequency_normalized_column
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
