import AdS4CFT3.ThermalHairPolarDynamicHorizonStaticCenter

/-!
# Common normalized true horizon center germ at every closed growing-half-plane frequency

The actual archived regular nonextremal advanced seed
solver constructs a genuine analytic family at every
z₀ with nonnegative real part. Evaluating the exact
advanced mixed and Hamiltonian rows at any ordinary
center yields the actual physical original constraint
at nearby z≠0. The static center certificate is a
special case with additional vanishing raw shift.
This uniform parameterized form enables one analytic
family on the full growing half-plane rather than
repeated separately normalized constructions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency FiniteTransfer UVScale
open scoped Topology

structure NormalizedFrequencyCenterGerm {R k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M) (γ l C V z₀:ℂ) where
  outer : ℝ
  metric : HorizonMetric R outer k d s
  tipSlab : ℝ
  tipOrdinary : R<tipSlab
  tipContained : tipSlab≤outer
  seeds : ℂ→Seed R tipSlab
  seedAnalytic : AnalyticSeedAt seeds z₀
  seedNormalized : ∀ᶠ z:ℂ in 𝓝 z₀,
    SeedODE tipOrdinary (restrictChart tipContained (canonicalSlab T metric)) d s k γ l z C V (seeds z)
  center : ℝ
  centerInterior : center∈Ioo R tipSlab
  sample : ℂ→Cell
  sampleIdentity : ∀z:ℂ,sample z=stationary center (s center) z
    (Complex.exp (z*(τ center:ℂ))) (advancedAt (seeds z) ⟨center,Ioo_subset_Icc_self centerInterior⟩)
  sampleAnalytic : AnalyticAt ℂ sample z₀
  originalConstraint : ∀ᶠ z:ℂ in 𝓝 z₀,z≠0→
    diagonal center (d center) (s center) (Z center) (p center) (b₀ center) γ l z (sample z)=0

def NormalizedStaticCenterGerm.asFrequency {R k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    {T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M} {γ l C V:ℂ}
    (K:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T γ l C V):
    NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T γ l C V 0:=
  ⟨K.outer,K.metric,K.tipSlab,K.tipOrdinary,K.tipContained,K.seeds,K.seedAnalytic,K.seedNormalized,
    K.center,K.centerInterior,K.sample,K.sampleIdentity,K.sampleAnalytic,
    eventually_nhdsWithin_iff.mp K.originalConstraint⟩

theorem actual_frequency_horizon_center_certificate {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ}
    {d s Z p b₀ M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b₀ M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b₀) (realLift M) g)
    (lp:0<l) {z₀:ℂ} (zp:0≤z₀.re) (C V:ℂ):
    Nonempty (NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T g l C V z₀):=by
  let b:=R+1
  have rb:R<b:=lt_add_one R
  obtain ⟨H,t,rt,tb,all⟩:=from_true_horizon_limits T rb (γ:=g) lp zp
  let a:ℝ:=(R+t)/2
  have ea:a∈Ioo R t:=by dsimp [a];constructor <;> linarith
  let x:Domain R t:=⟨a,Ioo_subset_Icc_self ea⟩
  let Q:=restrictChart tb (canonicalSlab T H)
  have rn:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.radius.trans ea.1).ne'
  have sn:(s a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.speed a ea.1).ne'
  have rz:=real_redshift_from_constraint_geometry G ea.1 (T.lapse a ea.1).ne'
  obtain ⟨_,inv,D,F,Z0,P,B,_,_⟩:=true_exterior_coefficients T H (restrictPoint tb x) ea.1
  have inv':Q.invRadius x=(x.val:ℂ)⁻¹:=inv
  have D':Q.lapse x=(d a:ℂ):=D
  have F':Q.speed x=(s a:ℂ):=F
  have Z':Q.redshift x=(Z a:ℂ):=by
    change Q.redshift x=(Z a:ℂ)
    rw [show Q.redshift x=((deriv s a+s a*(deriv d a/d a):ℝ):ℂ) from Z0,←rz]
  have P':Q.profile x=(p a:ℂ):=P
  have B':Q.potentialSlope x=(b₀ a:ℂ):=B
  obtain ⟨S,Sanalytic,E⟩:=all C V
  let v:=fun z:ℂ=>stationary x (s a:ℂ) z (Complex.exp (z*(τ a:ℂ))) (advancedAt (S z) x)
  have va:AnalyticAt ℂ v z₀:=real_ingoing_jet_analytic Sanalytic x (s a) (τ a)
  refine ⟨⟨b,H,t,rt,tb,S,Sanalytic,(E.mono fun _ h=>h.1),a,ea,v,(fun _=>rfl),va,?_⟩⟩
  filter_upwards [E] with z e zn
  obtain ⟨m,h⟩:=evaluated_seed_advanced_rows e.1 x inv' D' F' Z' P' B' rn
  exact advanced_center_original_constraint rn sn zn (d a) (Z a) (p a) (b₀ a) g l _ _ m h

#print axioms actual_frequency_horizon_center_certificate
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
