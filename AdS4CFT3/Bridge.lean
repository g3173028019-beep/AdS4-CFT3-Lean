import AdS4CFT3.BulkOperator
import AdS4CFT3.ScalarDictionary

/-!
# Certified geometry-to-scalar dictionary
Integrates independently derived volume/divergence formula and the regular
free-scalar boundary response. The source/response remains a classical
Euclidean wave-equation result, not the ABJM generating functional.
-/
namespace AdS4CFT3.Bridge
open Filter
open scoped Topology
noncomputable section

theorem divergence_eq_radialKG (L μ q z : ℝ) (hL : L ≠ 0) (hz : z ≠ 0)
    (f : ℝ → ℝ) (hf : DifferentiableAt ℝ (deriv f) z) :
    BulkOperator.divergenceKG L μ q f z = Scalar.radialKG μ q f z := by
  exact BulkOperator.divergenceKG_eq L μ q z hL hz f hf

/-- In an actual Euclidean Poincaré metric, a C² rescaled solution vanishing
at infinity has a uniquely forced boundary Dirichlet-to-Neumann response. -/
theorem geometric_boundary_response {L : ℝ} (hL : L ≠ 0)
    {p : Fin 3 → ℝ} (hp : 0 < Scalar.momentumNorm p)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (hbulk : ∀ z : ℝ, 0 < z →
      BulkOperator.divergenceKG L (-2) (Scalar.momentumNorm p) (fun t => t*u t) z = 0)
    (hinf : Tendsto u atTop (𝓝 0)) :
    deriv u 0 = -Scalar.momentumNorm p * u 0 ∧
      ∀ z : ℝ, 0 ≤ z → u z = u 0 * Scalar.profile (Scalar.momentumNorm p) z := by
  have hder : deriv (fun t : ℝ => t*u t) = fun t => u t + t*deriv u t := by
    funext t
    change deriv (id * u) t = u t + t*deriv u t
    simpa [id] using ((hasDerivAt_id t).mul (hu t).hasDerivAt).deriv
  have hdd : Differentiable ℝ (deriv (fun t : ℝ => t*u t)) := by
    rw [hder]
    exact hu.add (differentiable_id.mul hdu)
  apply Scalar.boundary_response_forced hp hu hdu _ hinf
  intro z hz
  rw [← divergence_eq_radialKG L (-2) (Scalar.momentumNorm p) z hL hz.ne'
    (fun t => t*u t) (hdd z)]
  exact hbulk z hz

end
end AdS4CFT3.Bridge
#print axioms AdS4CFT3.Bridge.divergence_eq_radialKG
#print axioms AdS4CFT3.Bridge.geometric_boundary_response
