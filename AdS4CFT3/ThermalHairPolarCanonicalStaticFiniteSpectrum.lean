import AdS4CFT3.ThermalHairPolarCanonicalPhysicalSourceAdapter
import AdS4CFT3.ThermalHairPolarLocalStaticCanonicalSource
import AdS4CFT3.ThermalHairPolarDynamicActualStaticSpectrumBound

/-!
# Actual canonical finite-hair source family with no static accumulation

The physical normalized advanced source family yields the
exact reduced canonical Robin characteristic. The archived
local seed and physical UV holomorphy through zero provides
its static analytic extension, without requiring that the
normalized dynamical susceptibility at zero coincide with
the separate equilibrium static response. The actual
off-axis flux, upper growth bound, and local analytic
extension then make the entire positive growth spectrum
finite for each fixed positive compact harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open DynamicChart DynamicChart.UVScale
open scoped Topology

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem canonical_all_positive_Robin_growth_finite
    (F:GeometricRates d s Z φ p)
    (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p))
    (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v)) γ lam r 4)) atTop (𝓝 0)):
    {r : ℝ | 0 < r ∧ RealRobinMode (canonicalWeylProblem R γ lam μ g d s Z φ p) κ (r:ℂ)}.Finite:=by
  let P:=canonicalWeylProblem R γ lam μ g d s Z φ p
  obtain ⟨S,m₀,m₁,a₀,a₁,b₀,b₁⟩:=H.canonical_actual_analytic_family F B
  let C:=S.toActualAnalyticSource B
  obtain ⟨D,N,DA,NA,E,A⟩:=H.canonical_source_determinants_static_extension F B.gpos.le B.lampos μ κ
  have matchRight:∀ᶠ z:ℂ in 𝓝 (0:ℂ),0<z.re→C.robinDet κ z=(κ:ℂ)*D z-N z:=by
    filter_upwards [E] with z e zpos
    obtain ⟨d,n⟩:=e zpos
    change ((κ:ℂ)*(S.m 0 z*S.α 1 z-S.m 1 z*S.α 0 z)-
      (S.m 0 z*S.β 1 z-S.m 1 z*S.β 0 z))=(κ:ℂ)*D z-N z
    rw [m₀,m₁,a₀,a₁,b₀,b₁,d,n]
    rfl
  exact C.robin_finite_with_true_static_extension B κ A matchRight bgQ

theorem canonical_all_complex_Robin_growth_finite
    (F:GeometricRates d s Z φ p)
    (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p))
    (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v)) γ lam r 4)) atTop (𝓝 0)):
    {z : ℂ | 0 < z.re ∧ RealRobinMode (canonicalWeylProblem R γ lam μ g d s Z φ p) κ z}.Finite:=by
  have fin:=H.canonical_all_positive_Robin_growth_finite F B κ bgQ
  apply (fin.image (fun r:ℝ=>(r:ℂ))).subset
  intro z hz
  have zi:=B.robin_growth_is_real hz.1 hz.2
  have e:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
  refine ⟨z.re,⟨hz.1,?_⟩,e⟩
  simpa only [e] using hz.2

end StationaryHair
#print axioms StationaryHair.canonical_all_complex_Robin_growth_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
