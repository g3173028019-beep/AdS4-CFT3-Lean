import AdS4CFT3.ThermalHairPolarDynamicNormalizedStaticUVGerm

/-!
# Actual normalized two-column UV source determinant germs through zero

Take the two physical advanced horizon normalizations
(C,V)=(1,0),(0,1), retaining the true horizon certificates.
The actual constrained exterior rays have six holomorphic
physical source/response readouts near z=0. Form the two
source determinants and the Robin pencil using these
actual readouts, not an independently postulated
analytic matrix. Identification with a canonical global
family is still explicitly required before using its
full positive-growth spectrum theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Window FiniteTransfer Frequency UniformBoundary UVScale
open scoped Topology

structure StaticUVSourceColumn where
  wave : ℂ→ℝ→Cell
  m : ℂ→ℂ
  α : ℂ→ℂ
  β : ℂ→ℂ

namespace StaticUVSourceColumn
def IsAnalytic (U:StaticUVSourceColumn):Prop:=
  AnalyticAt ℂ U.m 0∧AnalyticAt ℂ U.α 0∧AnalyticAt ℂ U.β 0

def determinant (U V:StaticUVSourceColumn) (z:ℂ):ℂ:=U.m z*V.α z-V.m z*U.α z
def numerator (U V:StaticUVSourceColumn) (z:ℂ):ℂ:=U.m z*V.β z-V.m z*U.β z
def robin (U V:StaticUVSourceColumn) (κ:ℝ) (z:ℂ):ℂ:=(κ:ℂ)*U.determinant V z-U.numerator V z

theorem source_determinants_analytic {U V:StaticUVSourceColumn}
    (A:U.IsAnalytic) (B:V.IsAnalytic) (κ:ℝ):
    AnalyticAt ℂ (U.determinant V) 0∧AnalyticAt ℂ (U.numerator V) 0∧
      AnalyticAt ℂ (U.robin V κ) 0:=by
  have D:AnalyticAt ℂ (U.determinant V) 0:=(A.1.mul B.2.1).sub (B.1.mul A.2.1)
  have N:AnalyticAt ℂ (U.numerator V) 0:=(A.1.mul B.2.2).sub (B.1.mul A.2.2)
  exact ⟨D,N,(analyticAt_const.mul D).sub N⟩
end StaticUVSourceColumn

def actualStaticUVColumn {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ}
    {d s Z φ p τ:ℝ→ℝ}
    {T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))}
    (E:∀a>R,RealExterior a d s Z φ p g)
    {C V:ℂ} (K:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T γ l C V) (μ₀:ℝ):
    StaticUVSourceColumn:=
  let H:=E K.center K.centerInterior.1
  let y:=H.propagated γ l K.sample
  ⟨fun z=>H.chart.solution γ l z (K.sample z),terminal (angularTrace y),
    terminal (slopeTrace y),scalePart μ₀ y⟩

theorem actual_static_pair_source_determinants
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g γ l:ℝ} {d s Z φ p τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p
      (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (E:∀a>R,RealExterior a d s Z φ p g) (Zn:∀r>R,Z r≠0)
    (F:GeometricRates d s Z φ p) (lp:0<l) {μ:ℝ} (mp:0<μ) (κ:ℝ):
    ∃K₁:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T γ l 1 0,
      ∃K₂:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T γ l 0 1,
      let U:=actualStaticUVColumn E K₁ μ
      let V:=actualStaticUVColumn E K₂ μ
      U.IsAnalytic∧V.IsAnalytic∧AnalyticAt ℂ (U.determinant V) 0∧
      AnalyticAt ℂ (U.numerator V) 0∧AnalyticAt ℂ (U.robin V κ) 0∧
      (∀ᶠ z:ℂ in 𝓝 0,
        Tendsto (fun r=>U.wave z r 2) atTop (𝓝 (U.m z)) ∧
        Tendsto (fun r=>V.wave z r 2) atTop (𝓝 (V.m z)) ∧
        BFPacket (dynBFLog μ) dynBFWeight (realLift s) (U.wave z) (U.α z) (U.β z)∧
        BFPacket (dynBFLog μ) dynBFWeight (realLift s) (V.wave z) (V.α z) (V.β z)):=by
  obtain ⟨K₁,A₁⟩:=actual_normalized_horizon_UV_static_germ (τ:=τ) T G E Zn F lp mp 1 0
  obtain ⟨K₂,A₂⟩:=actual_normalized_horizon_UV_static_germ (τ:=τ) T G E Zn F lp mp 0 1
  let U:=actualStaticUVColumn E K₁ μ;let V:=actualStaticUVColumn E K₂ μ
  have Uₐ:U.IsAnalytic:=⟨A₁.1,A₁.2.1,A₁.2.2.1⟩
  have Vₐ:V.IsAnalytic:=⟨A₂.1,A₂.2.1,A₂.2.2.1⟩
  obtain ⟨D,N,R⟩:=StaticUVSourceColumn.source_determinants_analytic Uₐ Vₐ κ
  refine ⟨K₁,K₂,Uₐ,Vₐ,D,N,R,?_⟩
  filter_upwards [A₁.2.2.2.2,A₂.2.2.2.2] with z u v
  exact ⟨u.1,v.1,u.2.1,v.2.1⟩

#print axioms actual_static_pair_source_determinants
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
