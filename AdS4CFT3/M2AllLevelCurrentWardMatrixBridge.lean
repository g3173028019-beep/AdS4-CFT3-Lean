import AdS4CFT3.M2TopologicalFICurrentWardBridge
import AdS4CFT3.M2SphericalFlavorCurrentMatrix
/-! # Intrinsic flavor-current matrix from the archived unsmeared mass limit -/
noncomputable section
open scoped Topology
namespace AdS4CFT3.MassGas.TwoSource
open Real Filter
/-- Full two-generator position-space current matrix in the source conventions
of the original chirals. The only physical input not derived by localization is Ward. -/
theorem physical_flavor_current_matrix_limit {k:ℕ}(hk:0<k)(v w:ℝ×ℝ)(CJ:ℕ→ℝ)
    (W:∀n,4*π^2*CJ n=sphereFlavorTau k n v w):
    Tendsto (fun n:ℕ=>CJ n/Tilt.size n) atTop
      (𝓝 (sqrt (2*(k:ℝ))/(6*π^3)*generatorPair v w)):=
  all_physical_flavor_two_points hk (Centered.hessian_limit hk) v w CJ W

end AdS4CFT3.MassGas.TwoSource
