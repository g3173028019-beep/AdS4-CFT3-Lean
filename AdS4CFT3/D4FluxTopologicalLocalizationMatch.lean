import AdS4CFT3.D4FluxHopfFIAsymptotic
import AdS4CFT3.M2TopologicalFICurrentWardBridge

/-! # The FI-localization / graviphoton current match

Bulk input: eleven-dimensional massless mixing, primitive quotient Killing
angle, positive-radius flux family, standard four-dimensional Maxwell
Dirichlet prescription. Independent boundary input: the *original* simultaneous
FI source, not a guessed single mass, and its unsmeared fixed-k Hessian.
This is a leading-order precision match. It does not equate the finite-N
localization observable to the tree bulk answer. -/
noncomputable section
namespace AdS4CFT3.D4FluxTopologicalLocalizationMatch
open Filter Real MassGas D4FluxHopfFIAsymptotic
open scoped Topology
theorem independent_tau {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell):
    Tendsto (fun n=>(TwoSource.localizedTauTop k n-bulk k R ell n)/Tilt.size n) atTop (𝓝 0) ∧
    Tendsto (fun n=>TwoSource.localizedTauTop k n/bulk k R ell n) atTop (𝓝 1):=
  match_tau K H (TwoSource.localizedTauTop k) (TwoSource.topological_tau_limit K)
/-- Finitely normalized CFT data need only satisfy the supersymmetric
S³ Ward identity; the bulk coefficient was *not* used to normalize it. -/
theorem independent_current {k:ℕ} (K:0<k) {R ell:ℕ→ℝ} (H:backgrounds k R ell)
    (J:ℕ→ℝ) (W:∀n,4*π^2*J n=TwoSource.localizedTauTop k n):
    Tendsto (fun n=>(J n-position k R ell n)/Tilt.size n) atTop (𝓝 0) ∧
    Tendsto (fun n=>J n/position k R ell n) atTop (𝓝 1) :=by
  apply match_position K H J
  simpa only [W] using TwoSource.topological_tau_limit K
end AdS4CFT3.D4FluxTopologicalLocalizationMatch
#print axioms AdS4CFT3.D4FluxTopologicalLocalizationMatch.independent_current
