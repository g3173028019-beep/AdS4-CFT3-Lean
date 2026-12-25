import AdS4CFT3.D4FluxSingleM2ChargedFusionTower
import AdS4CFT3.D4FluxNonExtremalChargedFusionWitten

/-! # Two genuine unit-source normalizations of the charged fusion family

Use the integral of the three specific lens functions above rather
than supplying a free compact Clebsch number. Compare with the
separate, finite-dimensional Wick matching. These are predictions
at N=1 and at large flux respectively, not assumed equal. -/
noncomputable section
namespace AdS4CFT3.D4FluxChargedFusionMeasuredDictionary
open Gravity MeasureTheory Real
open scoped ComplexConjugate
open HarmonicNorm (lensProbability)
open D4FluxChargedFusionTriangle (inletX inletY outlet cin cout)
open D4FluxNonExtremalChargedFusionWitten (coefficient vertex dim out leg radial reduced)
open D4FluxKKTraceFluxScalarMixing (kinetic)
def observed {k a b:ℕ} [NeZero k] (K:k∣a ∧k∣b) (P:ℝ):ℂ:=
  ((2*P*vertex a b*leg P (kinetic (a+2)) (cin a) (dim a)*
     leg P (kinetic (b+2)) (cin b) (dim b)*leg P (kinetic (a+b)) (cout (a+b)) (out a b)*radial a b:ℝ):ℂ)*
    ∫s,inletX K s*inletY K s*conj (outlet K s) ∂lensProbability k
theorem evaluate {k a b:ℕ} [NeZero k] (K:k∣a ∧k∣b) (P:ℝ):
    observed K P=(coefficient P a b:ℂ):=by
  rw [observed,(D4FluxChargedFusionTriangle.lens_measure K).2.2.2,coefficient];push_cast;ring
theorem comparison {k N a b:ℕ} [NeZero k] (K:k∣a ∧k∣b) (Npos:0<N)
    (A:2≤a) (B:2≤b) {R ell:ℝ} (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    observed K (D4FluxChargedQuadrupoleCubic.actionScale (R/2) (reducedNewton ell R k))^2=
      ((2*π*reduced a b/(81*sqrt (2*(k:ℝ)*(N:ℝ)^3)):ℝ):ℂ) ∧
    D4FluxSingleM2ChargedFusionTower.coefficient a b^2=(a+b).choose a ∧
    (a+b)/k=a/k+b/k :=by
  refine ⟨?_,D4FluxSingleM2ChargedFusionTower.binomial a b,(D4FluxSingleM2ChargedFusionTower.flux K.1 K.2).1⟩
  rw [evaluate,←Complex.ofReal_pow,
    D4FluxNonExtremalChargedFusionWitten.quantized (NeZero.pos k) Npos A B U E F]
end AdS4CFT3.D4FluxChargedFusionMeasuredDictionary
#print axioms AdS4CFT3.D4FluxChargedFusionMeasuredDictionary.comparison
