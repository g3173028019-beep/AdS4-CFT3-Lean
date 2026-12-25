import AdS4CFT3.ThermalHairPolarDynamicGlobalStaticNormalizedColumn
import AdS4CFT3.ThermalHairPolarDynamicStaticUVRealGeometry
import AdS4CFT3.ThermalHairPolarDynamicReducedTipAdapter
import AdS4CFT3.ThermalHairPolarNonextremalClockDivergence
import AdS4CFT3.ThermalHairPolarDynamicOpticalPhase
import AdS4CFT3.ThermalHairPolarDynamicNormalizedIncomingFamilyGlue
import AdS4CFT3.ThermalHairPolarDynamicFullNormalizedTraceGlue
import AdS4CFT3.ThermalHairPolarDynamicClosedAdvancedTracePair

/-!
# Genuine local canonical incoming source pencil through the static point

Both actual normalized advanced horizon columns extend to
full original on-shell physical fields at positive Re z
near zero. Their true tip optical decay and (1,0)/(0,1)
regular size/matter normalization make a basis of the
physical four-state canonical decaying plane, by the
already checked canonical independence and spanning
theorems. Thus the local *actual* physical source matrix
has analytic entries through z=0. No matching to a
separately postulated global analytic normalization is
required for its determinant zero criteria.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window FiniteTransfer Frequency UniformBoundary UVScale
open scoped Topology

structure LocalCanonicalStaticPencil (P:PhysicalWeylProblem) where
  m : Fin 2→ℂ→ℂ
  α : Fin 2→ℂ→ℂ
  β : Fin 2→ℂ→ℂ
  mAnalytic : ∀i,AnalyticAt ℂ (m i) 0
  αAnalytic : ∀i,AnalyticAt ℂ (α i) 0
  βAnalytic : ∀i,AnalyticAt ℂ (β i) 0
  physical : ∀ᶠ z:ℂ in 𝓝 0,0<z.re→∃S:PhysicalIncomingBasis P z,
    (∀i,S.m i=m i z)∧(∀i,S.α i=α i z)∧(∀i,S.β i=β i z)

theorem actual_local_regular_full_frequency_family
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    {z₀:ℂ} (zp:0≤z₀.re):
    Nonempty (LocalFullRegularAdvancedFamily
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ τ z₀):=by
  let P:PhysicalWeylProblem:=⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩
  let G:=B.geom
  have Zn(r:ℝ)(hr:R<r):Z r≠0:=((true_exterior_enthalpy_redshift_positive T G).2.1 r hr).ne'
  let E:∀a>R,RealExterior a d s Z φ p g:=fun a ha=>
    physicalQuarticRealExterior G (fun r hr=>(field r hr).continuousAt) Zn ha
  obtain ⟨K₀,C₀⟩:=actual_global_frequency_regular_full_column (τ:=τ) T G clock B.gpos.le B.lampos E F B.mupos zp 1 0
  obtain ⟨K₁,C₁⟩:=actual_global_frequency_regular_full_column (τ:=τ) T G clock B.gpos.le B.lampos E F B.mupos zp 0 1
  let H₀:=E K₀.center K₀.centerInterior.1
  let H₁:=E K₁.center K₁.centerInterior.1
  let y₀:=H₀.propagated γ l K₀.sample
  let y₁:=H₁.propagated γ l K₁.sample
  let m:Fin 2→ℂ→ℂ:=![terminal (angularTrace y₀),terminal (angularTrace y₁)]
  let α:Fin 2→ℂ→ℂ:=![terminal (slopeTrace y₀),terminal (slopeTrace y₁)]
  let β:Fin 2→ℂ→ℂ:=![scalePart μ y₀,scalePart μ y₁]
  let hc:Fin 2→ℂ→ℂ:=![terminal (shearCut y₀),terminal (shearCut y₁)]
  let jc:Fin 2→ℂ→ℂ:=![terminal (momentumCut d s y₀),terminal (momentumCut d s y₁)]
  have ha(i:Fin 2):AnalyticAt ℂ (hc i) z₀:=by fin_cases i;exact C₀.2.2.2.1;exact C₁.2.2.2.1
  have ja(i:Fin 2):AnalyticAt ℂ (jc i) z₀:=by fin_cases i;exact C₀.2.2.2.2.1;exact C₁.2.2.2.2.1
  have ma(i:Fin 2):AnalyticAt ℂ (m i) z₀:=by fin_cases i;exact C₀.1;exact C₁.1
  have aa(i:Fin 2):AnalyticAt ℂ (α i) z₀:=by fin_cases i;exact C₀.2.1;exact C₁.2.1
  have ba(i:Fin 2):AnalyticAt ℂ (β i) z₀:=by fin_cases i;exact C₀.2.2.1;exact C₁.2.2.1
  refine ⟨⟨m,α,β,hc,jc,ma,aa,ba,ha,ja,?_⟩⟩
  filter_upwards [C₀.2.2.2.2.2,C₁.2.2.2.2.2] with z first second
  intro nonnegative zn
  obtain ⟨F₀,c₀,v₀⟩:=first nonnegative zn
  obtain ⟨F₁,c₁,v₁⟩:=second nonnegative zn
  let a₀:=fun r:ℝ=>advancedAt (K₀.seeds z) (projIcc R K₀.tipSlab K₀.tipOrdinary.le r)
  let a₁:=fun r:ℝ=>advancedAt (K₁.seeds z) (projIcc R K₁.tipSlab K₁.tipOrdinary.le r)
  let A₀:=advancedAt (K₀.seeds z) (horizonPoint K₀.tipOrdinary.le)
  let A₁:=advancedAt (K₁.seeds z) (horizonPoint K₁.tipOrdinary.le)
  let h:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  let w₀:=fun r:ℝ=>if r≤K₀.center then stationary r (s r) z (h r) (a₀ r) else H₀.chart.solution γ l z (K₀.sample z) r
  let w₁:=fun r:ℝ=>if r≤K₁.center then stationary r (s r) z (h r) (a₁ r) else H₁.chart.solution γ l z (K₁.sample z) r
  let w:Fin 2→ℝ→Cell:=![w₀,w₁]
  let a:Fin 2→ℝ→Advanced:=![a₀,a₁]
  let A:Fin 2→Advanced:=![A₀,A₁]
  let mz:=fun i=>m i z;let az:=fun i=>α i z;let bz:=fun i=>β i z
  have phys(i:Fin 2):FullRegularAdvancedColumn P z (mz i) (az i) (bz i) (hc i z) (jc i z) (w i) h (a i) (A i):=by
    fin_cases i
    · exact F₀
    · exact F₁
  let N:FullRegularAdvancedPair P τ z:=
    ⟨w,mz,az,bz,(fun i=>hc i z),(fun i=>jc i z),a,A,phys,c₀,c₁,v₀,v₁⟩
  exact ⟨N,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩

theorem actual_local_normalized_full_frequency_family
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    {z₀:ℂ} (zp:0≤z₀.re):
    Nonempty (LocalFullNormalizedIncomingFamily
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ τ z₀):=by
  obtain ⟨L⟩:=actual_local_regular_full_frequency_family T B clock field F zp
  obtain ⟨sl,zl⟩:=actual_horizon_real_speed_redshift_limits T B.geom
  let tip:=ReducedPhysicalTip.fromNonextremalRealLimits B T.lapseTipPos T.gravity
    T.lapseTip sl zl T.scalarTip T.potentialTip
  have hclock:=true_nonextremal_optical_clock_atBot T.gravity T.speed T.speedRatio clock
  exact ⟨L.toGrowingFamily tip (fun z positive=>actual_optical_factor_zero hclock positive)⟩


theorem actual_local_normalized_frequency_family
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p)
    {z₀:ℂ} (zp:0≤z₀.re):
    Nonempty (LocalNormalizedIncomingFamily
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩ τ z₀):=by
  obtain ⟨H⟩:=actual_local_normalized_full_frequency_family T B clock field F zp
  exact ⟨H.toSource⟩


theorem actual_local_canonical_static_pencil
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p):
    Nonempty (LocalCanonicalStaticPencil
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩):=by
  obtain ⟨L⟩:=actual_local_normalized_frequency_family T B clock field F (z₀:=0) (by norm_num)
  refine ⟨⟨L.m,L.α,L.β,L.mAnalytic,L.αAnalytic,L.βAnalytic,?_⟩⟩
  filter_upwards [L.physical] with z h zp
  obtain ⟨N,_,m,a,b⟩:=h zp
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  exact ⟨N.physicalBasis B zn,m,a,b⟩

def actual_global_analytic_physical_family
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p):
    AnalyticIncomingSource
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩:=
  actual_analytic_incoming_from_local_normalized B τ
    (fun z hz=>actual_local_normalized_frequency_family T B clock field F hz.le)

def actual_global_analytic_full_physical_family
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l μ:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (B:WeylBackground ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩)
    (clock:∀r>R,HasDerivAt τ (1/s r) r)
    (field:∀r>R,HasDerivAt φ (p r) r) (F:GeometricRates d s Z φ p):
    FullAnalyticIncomingSource
      ⟨R,γ,l,μ,d,s,Z,p,fun r=>quarticPrime g (φ r),fun r=>quarticHessian g (φ r)⟩:=
  actual_analytic_full_incoming_from_local_normalized B τ
    (fun z hz=>actual_local_normalized_full_frequency_family T B clock field F hz.le)

#print axioms actual_local_regular_full_frequency_family
#print axioms actual_local_normalized_full_frequency_family
#print axioms actual_global_analytic_full_physical_family
#print axioms actual_local_normalized_frequency_family
#print axioms actual_local_canonical_static_pencil
#print axioms actual_global_analytic_physical_family
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
