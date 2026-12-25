import AdS4CFT3.ThermalHairPolarCanonicalStaticFiniteSpectrum
import AdS4CFT3.ThermalHairPolarDynamicCompactStaticSpectrum
import AdS4CFT3.ThermalHairPolarDynamicSmoothTipHighAngular

/-!
# Complete compact harmonic/growth frequency counting for the actual stationary hair family

For a smooth nonextremal finite-haired physical
background the true high-angular instability exclusion
and true normalized source family through z=0 remove
the two possible directions in which infinitely many
growing modes could accumulate. This original-name
integration requires the old local static source germ
and physical packet adapter, not a separately assumed
holomorphic determinant or compact support in frequency.
The zero harmonic, exceptional sectors and possible
ungrowing imaginary-axis spectra remain distinct.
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

theorem canonical_compact_all_Robin_growth_finite {ι:Type*} (K:CompactHarmonicSpectrum ι)
    (F:GeometricRates d s Z φ p)
    (B:WeylBackground (canonicalWeylProblem R γ lam μ g d s Z φ p))
    (C:∀i,WeylBackground (canonicalWeylProblem R γ (K.eigenvalue i) μ g d s Z φ p))
    {κ a:ℝ} (ra:R<a) (cut:∀r≥a,0<robinEll μ κ r)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates d s Z p
      (fun v=>quarticPrime g (φ v)) (fun v=>quarticHessian g (φ v)) γ lam r 4)) atTop (𝓝 0)):
    {x : ι × ℂ | 0 < x.2.re ∧ RealRobinMode
      (canonicalWeylProblem R γ (K.eigenvalue x.1) μ g d s Z φ p) κ x.2}.Finite:=by
  let P:=canonicalWeylProblem R γ lam μ g d s Z φ p
  have J(r:ℝ)(hr:R<r):HasDerivAt p (deriv p r) r:=by
    have h:HasDerivAt p (d r*quarticPrime g (φ r)/s r-2*p r/r-Z r*p r/s r+γ*r*(p r)^3) r:=by
      simpa [canonicalWeylProblem,realLift,scalarGradientJet,Function.comp_def,
        ←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_div] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (B.geom.gradient r hr)
    rw [h.deriv]
    exact h
  obtain ⟨L,L0,high⟩:=actual_smooth_tip_high_angular_no_complex_growth B ra cut H.tip.lapse J
    H.tip.scalarTip H.tip.scalarNormal bgQ
  refine compact_growth_positive_real_spectrum_finite K
    (G:=fun i z=>RealRobinMode (canonicalWeylProblem R γ (K.eigenvalue i) μ g d s Z φ p) κ z) (L:=L) ?_ ?_ ?_
  · intro i hi z hz
    exact high _ hi (C i) z hz
  · intro i z hz W
    exact (C i).robin_growth_is_real hz W
  · intro i
    exact H.canonical_all_positive_Robin_growth_finite F (C i) κ bgQ

end StationaryHair
#print axioms StationaryHair.canonical_compact_all_Robin_growth_finite
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
