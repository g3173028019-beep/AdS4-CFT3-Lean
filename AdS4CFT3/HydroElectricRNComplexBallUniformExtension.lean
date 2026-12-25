import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-!
# Uniform boundary convergence promotes to complex closed-ball convergence

For a family of holomorphic response functions, both
response and limiting curve continuous on the closed disk,
the actual maximum modulus principle applied to their
difference promotes uniform convergence on the boundary
sphere to uniform convergence throughout the disk. This
is the precise analytic step needed to remove an isolated
apparent algebraic-special ray without evaluating a
singular formal quotient there.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

theorem complex_uniform_on_ball_of_sphere {ι:Type*} {l:Filter ι}
    {F:ι→ℂ→ℂ} {g:ℂ→ℂ} {c:ℂ} {r:ℝ} (hr:0<r)
    (FD:∀i,DiffContOnCl ℂ (F i) (ball c r)) (gD:DiffContOnCl ℂ g (ball c r))
    (H:TendstoUniformlyOn F g l (sphere c r)):
    TendstoUniformlyOn F g l (closedBall c r):=by
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε ep
  filter_upwards [H (ε/2) (by positivity)] with i I
  intro z Z
  have Z':z∈closure (ball c r):=by rw [_root_.closure_ball c hr.ne'];exact Z
  have A:∀w∈frontier (ball c r),‖F i w-g w‖≤ε/2:=by
    intro w W
    have WS:=frontier_ball_subset_sphere W
    have E:=I w WS
    rw [dist_comm,dist_eq_norm] at E
    exact E.le
  have Q:=Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ((FD i).sub gD) A Z'
  rw [dist_comm,dist_eq_norm]
  exact Q.trans_lt (by linarith)

end AdS4CFT3.Planar.Hydro.FiniteKStability
